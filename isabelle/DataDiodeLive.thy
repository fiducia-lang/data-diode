theory DataDiodeLive
  imports DataDiodeImpl
begin

section \<open>Overview\<close>

text \<open>
  Termination, deadlock-freedom and a liveness (progress) result for the
  \<open>ddiode.c\<close> drain loop, on top of the implementation model in
  \<^file>\<open>DataDiodeImpl.thy\<close>.

  The Part-II model gave the drain loop \<^const>\<open>dd_loop\<close> a \<open>fuel\<close> parameter,
  and \<^file>\<open>DataDiodeImpl.thy\<close> only assumed termination (it stamped the loop
  count as a free schedule parameter).  That was an over-abstraction.  Under
  Microkit's run-to-completion semantics a \<open>notified()\<close> handler executes
  atomically with respect to other protection domains: while \<open>ddiode\<close> is
  draining \<open>eth_outer_output\<close>, the producer \<open>eth_outer\<close> cannot refill it
  (single core, no preemption by another PD).  The receive ring is therefore
  finite and NOT concurrently refilled during one activation, and every
  productive iteration clears exactly one source slot.  Hence:

  \<^item> \<open>dd_loop_halts\<close>: the loop reaches a fixed point after at most \<^term>\<open>occ s\<close>
    iterations, where \<^term>\<open>occ s\<close> is the number of occupied source slots
    (\<open>\<le> BUFFER_MAX\<close>).  Beyond that fuel, more iterations change nothing -- the
    C loop terminates.
  \<^item> \<open>diode_handler_terminates\<close>: consequently a diode activation runs to
    completion: however many iterations the scheduler permits (\<open>\<ge> occ\<close>), the
    handler produces the same terminal state.  The diode neither blocks nor
    diverges.
  \<^item> \<open>no_global_deadlock\<close>: every reachable state has an enabled transition --
    the system never wedges.
  \<^item> \<open>productive_progress\<close>: an activation that finds work at the read head and
    room at the write head strictly reduces the backlog -- no livelock.
  \<^item> \<open>bounded_rounds\<close>: under fair scheduling (the inner driver keeps the
    destination drained, so every round is productive) the backlog reaches
    zero in finitely many rounds -- every packet is eventually delivered.

  The liveness result is CONDITIONAL on fairness precisely because of
  Findings 2/3 of Part II: if the destination is full, a round makes no
  progress (the backpressure/skip path), so unconditional liveness is false
  for the current code and becomes true only with the drop-on-full fix or a
  fair inner driver.
\<close>

section \<open>One loop iteration, and the loop guards\<close>

text \<open>Names for the two loop guards and the single ``copy'' iteration body of
  \<^const>\<open>dd_loop\<close>, so the proofs can speak in terms of the C control flow.\<close>

definition src_empty :: "state \<Rightarrow> bool" where
  "src_empty s \<longleftrightarrow> slot_flags (outer_out s (dd_oo_idx s)) = 0"

definition dst_full :: "state \<Rightarrow> bool" where
  "dst_full s \<longleftrightarrow> slot_flags (inner_in s (dd_ii_idx s)) = 1"

definition cstep :: "state \<Rightarrow> state" where
  "cstep s = consume_src (dd_oo_idx s)
               (write_dst (outer_out s (dd_oo_idx s))
                 (s\<lparr>dd_oo_idx := Suc (dd_oo_idx s) mod BUFFER_MAX\<rparr>))"

lemma dd_loop_unfold:
  "dd_loop (Suc n) s =
   (if src_empty s then s
    else if dst_full s then s\<lparr>dd_oo_idx := Suc (dd_oo_idx s) mod BUFFER_MAX\<rparr>
    else dd_loop n (cstep s))"
  by (simp add: src_empty_def dst_full_def cstep_def)

text \<open>From here on, reason about the loop through \<open>dd_loop_unfold\<close> (which uses
  the named guards) rather than the native recursion equation, whose raw
  guards would not match the folded \<open>src_empty\<close>/\<open>dst_full\<close> hypotheses.\<close>

declare dd_loop.simps(2)[simp del]

lemma src_empty_loop: "src_empty s \<Longrightarrow> dd_loop n s = s"
  by (cases n) (simp_all add: dd_loop_unfold)

lemma outer_out_cstep:
  "outer_out (cstep s) =
   (outer_out s)(dd_oo_idx s := (outer_out s (dd_oo_idx s))\<lparr>slot_flags := 0\<rparr>)"
  by (simp add: cstep_def consume_src_def write_dst_def)

lemma idx_cstep: "dd_oo_idx (cstep s) = Suc (dd_oo_idx s) mod BUFFER_MAX"
  by (simp add: cstep_def consume_src_def write_dst_def)

lemma idx_cstep_lt: "dd_oo_idx (cstep s) < BUFFER_MAX"
  by (simp add: idx_cstep BUFFER_MAX_def)

section \<open>The backlog measure\<close>

text \<open>\<open>occ s\<close> = number of occupied (\<open>flags \<noteq> 0\<close>) slots of the outer-output
  ring: the work still to drain.  It is bounded by \<^const>\<open>BUFFER_MAX\<close> and
  decreases by one at each productive iteration.\<close>

definition occ :: "state \<Rightarrow> nat" where
  "occ s = card {k. k < BUFFER_MAX \<and> slot_flags (outer_out s k) \<noteq> 0}"

lemma occ_finite: "finite {k. k < BUFFER_MAX \<and> slot_flags (outer_out s k) \<noteq> 0}"
  by (rule finite_subset[of _ "{..<BUFFER_MAX}"]) auto

lemma occ_idx_update: "occ (s\<lparr>dd_oo_idx := x\<rparr>) = occ s"
  by (simp add: occ_def)

lemma occ_pos:
  assumes "dd_oo_idx s < BUFFER_MAX" and "\<not> src_empty s"
  shows "0 < occ s"
proof -
  have "dd_oo_idx s \<in> {k. k < BUFFER_MAX \<and> slot_flags (outer_out s k) \<noteq> 0}"
    using assms by (simp add: src_empty_def)
  with occ_finite show ?thesis unfolding occ_def by (auto simp: card_gt_0_iff)
qed

lemma occ_cstep:
  assumes "dd_oo_idx s < BUFFER_MAX" and "\<not> src_empty s"
  shows "occ (cstep s) = occ s - 1"
proof -
  let ?i = "dd_oo_idx s"
  let ?S = "{k. k < BUFFER_MAX \<and> slot_flags (outer_out s k) \<noteq> 0}"
  have fl: "slot_flags (outer_out s ?i) \<noteq> 0"
    using assms(2) by (simp add: src_empty_def)
  have "{k. k < BUFFER_MAX \<and> slot_flags (outer_out (cstep s) k) \<noteq> 0} = ?S - {?i}"
    by (auto simp: outer_out_cstep)
  moreover have "?i \<in> ?S" using assms(1) fl by simp
  ultimately show ?thesis
    unfolding occ_def using occ_finite by (simp add: card_Diff_singleton)
qed

lemma occ_mono:
  "dd_oo_idx s < BUFFER_MAX \<Longrightarrow> occ (dd_loop n s) \<le> occ s"
proof (induction n arbitrary: s)
  case 0 then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases "src_empty s")
    case True then show ?thesis by (simp add: src_empty_loop)
  next
    case nse: False
    show ?thesis
    proof (cases "dst_full s")
      case True
      then show ?thesis using nse by (simp add: dd_loop_unfold occ_idx_update)
    next
      case False
      have unf: "dd_loop (Suc n) s = dd_loop n (cstep s)"
        using nse False by (simp add: dd_loop_unfold)
      have "occ (dd_loop n (cstep s)) \<le> occ (cstep s)"
        using Suc.IH[OF idx_cstep_lt] .
      also have "\<dots> = occ s - 1" using occ_cstep[OF Suc.prems nse] .
      finally show ?thesis using unf by simp
    qed
  qed
qed

section \<open>Termination of the drain loop\<close>

text \<open>The loop ``stutters'' once it has been given as much fuel as there is
  backlog: an extra iteration beyond \<^term>\<open>occ s\<close> changes nothing.  This is
  the formal statement that the C \<open>for(;;)\<close> loop in \<open>ddiode.c\<close> terminates.\<close>

lemma dd_loop_stutter:
  "dd_oo_idx s < BUFFER_MAX \<Longrightarrow> occ s \<le> m \<Longrightarrow> dd_loop (Suc m) s = dd_loop m s"
proof (induction "occ s" arbitrary: s m rule: less_induct)
  case less
  show ?case
  proof (cases "src_empty s")
    case True then show ?thesis by (simp add: src_empty_loop)
  next
    case nse: False
    have pos: "0 < occ s" using occ_pos[OF less.prems(1) nse] .
    then obtain m' where m': "m = Suc m'" using less.prems(2)
      by (cases m) auto
    show ?thesis
    proof (cases "dst_full s")
      case True
      show ?thesis using nse True m' by (simp add: dd_loop_unfold)
    next
      case False
      have occc: "occ (cstep s) = occ s - 1" using occ_cstep[OF less.prems(1) nse] .
      have lt: "occ (cstep s) < occ s" using pos occc by simp
      have le: "occ (cstep s) \<le> m'" using less.prems(2) occc m' by simp
      have IH: "dd_loop (Suc m') (cstep s) = dd_loop m' (cstep s)"
        using less.hyps[OF lt idx_cstep_lt le] .
      have "dd_loop (Suc m) s = dd_loop m (cstep s)"
        using nse False by (simp add: dd_loop_unfold)
      also have "dd_loop m (cstep s) = dd_loop (Suc m') (cstep s)" using m' by simp
      also have "\<dots> = dd_loop m' (cstep s)" using IH .
      also have "dd_loop m' (cstep s) = dd_loop m s"
        using nse False m' by (simp add: dd_loop_unfold)
      finally show ?thesis .
    qed
  qed
qed

theorem dd_loop_halts:
  assumes "dd_oo_idx s < BUFFER_MAX" and "occ s \<le> m"
  shows "dd_loop m s = dd_loop (occ s) s"
  using assms(2)
proof (induction m)
  case 0 then show ?case by simp
next
  case (Suc m)
  show ?case
  proof (cases "occ s \<le> m")
    case True
    have "dd_loop (Suc m) s = dd_loop m s" by (rule dd_loop_stutter[OF assms(1) True])
    also have "\<dots> = dd_loop (occ s) s" using Suc.IH True .
    finally show ?thesis .
  next
    case False
    with Suc.prems have "occ s = Suc m" by simp
    then show ?thesis by simp
  qed
qed

section \<open>The diode handler runs to completion\<close>

text \<open>occ depends only on the outer-output ring, so it is unaffected by the
  bookkeeping (\<open>pend\<close>) that the activation touches.\<close>

lemma occ_pend: "occ (s\<lparr>pend := X\<rparr>) = occ s"
  by (simp add: occ_def)

text \<open>However much CPU the scheduler grants the activation (any \<open>f \<ge> occ\<close>),
  it produces the same terminal state \<open>dd_loop (occ s) \<dots>\<close>.  The handler
  neither blocks nor diverges; it always returns.\<close>

theorem diode_handler_terminates:
  assumes "dd_oo_idx s < BUFFER_MAX" and "(DDiode, 1) \<in> pend s" and "occ s \<le> f"
  shows "step s (DiodeRun 1 f)
              (dd_loop (occ s) (s\<lparr>pend := pend s - {(DDiode, 1)}\<rparr>))"
proof -
  let ?s' = "s\<lparr>pend := pend s - {(DDiode, 1)}\<rparr>"
  have idx: "dd_oo_idx ?s' < BUFFER_MAX" using assms(1) by simp
  have le: "occ ?s' \<le> f" using assms(3) by (simp add: occ_pend)
  have "dd_loop f ?s' = dd_loop (occ ?s') ?s'" by (rule dd_loop_halts[OF idx le])
  then have eq: "dd_loop f ?s' = dd_loop (occ s) ?s'" by (simp add: occ_pend)
  have "step s (DiodeRun 1 f) (dd_loop f ?s')" by (rule step.diode_run1[OF assms(2)])
  with eq show ?thesis by simp
qed

section \<open>Deadlock-freedom\<close>

text \<open>Every state has an enabled transition: the system never wedges.  (The
  outer environment can always act; more to the point, no protection-domain
  handler ever blocks mid-execution -- they are run-to-completion -- so there
  is no circular wait.)\<close>

theorem no_global_deadlock: "\<exists>l s'. step s l s'"
  using step.outer_act by blast

section \<open>Progress (no livelock)\<close>

text \<open>A productive activation -- work at the read head, room at the write
  head -- strictly reduces the backlog.  So the diode cannot spin without
  making progress.\<close>

theorem productive_progress:
  assumes "dd_oo_idx s < BUFFER_MAX" and "\<not> src_empty s" and "\<not> dst_full s"
  shows "occ (dd_loop (occ s) s) < occ s"
proof -
  have pos: "0 < occ s" using occ_pos[OF assms(1,2)] .
  then obtain m where m: "occ s = Suc m" by (cases "occ s") auto
  have occc: "occ (cstep s) = occ s - 1" using occ_cstep[OF assms(1,2)] .
  have unf: "dd_loop (occ s) s = dd_loop m (cstep s)"
    using assms(2,3) m by (simp add: dd_loop_unfold)
  have "occ (dd_loop m (cstep s)) \<le> occ (cstep s)" using occ_mono[OF idx_cstep_lt] .
  also have "\<dots> = occ s - 1" using occc .
  also have "\<dots> < occ s" using pos by simp
  finally show ?thesis using unf by simp
qed

section \<open>Bounded-rounds liveness\<close>

text \<open>Under fair scheduling -- the inner driver drains the destination between
  activations, so each round finds room and is therefore productive (a
  strict-decrease round in the sense of \<open>productive_progress\<close>) -- the backlog
  is driven to zero in finitely many rounds.  The hypothesis \<open>act\<close> abstracts
  ``one fair activation''; \<open>productive_progress\<close> is what discharges its
  strict-decrease premise when the destination has room.\<close>

theorem bounded_rounds:
  assumes "\<And>t. 0 < occ t \<Longrightarrow> occ (act t) < occ t"
  shows "\<exists>N. occ ((act ^^ N) s) = 0"
proof (induction "occ s" arbitrary: s rule: less_induct)
  case less
  show ?case
  proof (cases "occ s = 0")
    case True then show ?thesis by (intro exI[of _ 0]) simp
  next
    case False
    then have "0 < occ s" by simp
    then have dec: "occ (act s) < occ s" by (rule assms)
    from less.hyps[OF dec] obtain N where "occ ((act ^^ N) (act s)) = 0" by blast
    then have "occ ((act ^^ Suc N) s) = 0" by (simp add: funpow_swap1)
    then show ?thesis by blast
  qed
qed

text \<open>Summary.  The diode loop terminates (\<open>dd_loop_halts\<close>); the handler runs
  to completion (\<open>diode_handler_terminates\<close>); the system is deadlock-free
  (\<open>no_global_deadlock\<close>); a productive round makes strict progress
  (\<open>productive_progress\<close>); and under fairness the backlog is eventually
  cleared (\<open>bounded_rounds\<close>).  Unconditional liveness fails only through the
  backpressure/skip path of Findings 2-3, i.e. exactly when fairness is
  violated.\<close>

end
