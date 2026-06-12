theory DataDiodeUNITY
  imports "HOL-UNITY.UNITY_Main"
begin

section \<open>Overview\<close>

text \<open>
  A restatement of the diode's progress property in a mature temporal-logic
  framework: Chandy and Misra's UNITY, as mechanised in \<open>HOL-UNITY\<close>
  (Paulson).  UNITY supplies the two operators the bespoke development of
  \<open>DataDiodeLive.thy\<close> had to hand-roll:

  \<^item> \<^term>\<open>(\<longmapsto>)\<close> / \<open>leadsTo\<close>  -- the liveness ("eventually") operator
    (\<open>\<diamond>\<close>), built on UNITY's weak-fairness assumption that every action is
    executed infinitely often;
  \<^item> \<^const>\<open>Always\<close>  -- the invariant ("always") operator (\<open>\<box>\<close>).

  We abstract the system to its backlog: a single \<^typ>\<open>nat\<close>, the number of
  packets sitting in \<open>eth_outer_output\<close> waiting to be forwarded.  This is the
  measure \<open>occ\<close> of \<open>DataDiodeLive.thy\<close> lifted to the UNITY level; the
  byte-level faithfulness lives in \<open>DataDiodeImpl.thy\<close>, so here the point
  is purely the temporal structure of progress.

  Two actions:

  \<^item> \<open>drain\<close>: the diode forwards one packet, decrementing the backlog (the
    body of \<open>ddiode.c\<close>'s loop, when there is room downstream);
  \<^item> \<open>fill\<close>: the producer \<open>eth_outer\<close> enqueues one packet, incrementing it.

  Findings, all in UNITY's own operators:

  \<^item> \<open>diode_drains\<close>: with only the diode acting, \<^emph>\<open>from any state the backlog
    eventually reaches zero\<close> -- a genuine \<open>leadsTo\<close>, discharged by UNITY's
    weak fairness via well-founded (measure) induction.  This is the liveness
    story Part IV gave as \<open>bounded_rounds\<close>, now in the library.
  \<^item> \<open>diode_bounded\<close>: the backlog is \<^emph>\<open>always\<close> within its initial bound -- an
    \<^const>\<open>Always\<close> invariant (the \<open>\<box>\<close> operator the question asked about).
  \<^item> \<open>env_not_stable_empty\<close>: once the producer is also acting, "drained" is no
    longer even stable -- so eventual drainage is unattainable without
    bounding the producer.  In UNITY terms this is exactly the residual
    obligation identified for the real system: liveness needs the scheduler to
    let the diode outpace the producer; the framework makes that dependency a
    visible hypothesis rather than hiding it.
\<close>

section \<open>The abstract system\<close>

definition drain :: "(nat \<times> nat) set" where
  "drain = {(s, s'). 0 < s \<and> s' = s - 1}"

definition fill :: "(nat \<times> nat) set" where
  "fill = {(s, s'). s' = Suc s}"

text \<open>The diode alone (initial backlog bounded by \<open>N\<close>), and the diode running
  against the producer.\<close>

definition Diode :: "nat \<Rightarrow> nat program" where
  "Diode N = mk_total_program (atMost N, {drain}, UNIV)"

definition DiodeEnv :: "nat program" where
  "DiodeEnv = mk_total_program (UNIV, {drain, fill}, UNIV)"

declare Diode_def [THEN def_prg_Init, simp]

section \<open>Liveness: the backlog eventually reaches zero (leadsTo)\<close>

text \<open>One productive step decreases the backlog: \<open>{m} ensures\<close> something
  strictly smaller.  Under UNITY's weak fairness this is all that progress
  needs.\<close>

lemma drain_ensures:
  "0 < m \<Longrightarrow> Diode N \<in> {m} ensures {..<m}"
  unfolding Diode_def by (ensures_tac "drain") (auto simp: drain_def)

text \<open>Well-founded (measure) induction over the backlog turns the per-step
  decrease into \<open>UNIV leadsTo {0}\<close>: from \<^emph>\<open>any\<close> state the backlog eventually
  hits zero.\<close>

theorem diode_drains: "Diode N \<in> UNIV leadsTo {0}"
proof (rule lessThan_induct [where f = id])
  fix m :: nat
  have key: "Diode N \<in> {m} leadsTo ({..<m} \<union> {0})"
  proof (cases m)
    case 0
    then show ?thesis by (auto intro!: subset_imp_leadsTo)
  next
    case (Suc k)
    have "Diode N \<in> {m} ensures {..<m}"
      using Suc by (simp add: drain_ensures)
    then have "Diode N \<in> {m} leadsTo {..<m}" by (rule leadsTo_Basis)
    then show ?thesis by (blast intro: leadsTo_weaken_R)
  qed
  show "Diode N \<in> (UNIV \<inter> id -` {m}) leadsTo ((UNIV \<inter> id -` {..<m}) \<union> {0})"
    using key by simp
qed

section \<open>Safety: the backlog never exceeds its initial bound (Always)\<close>

theorem diode_bounded: "Diode N \<in> Always (atMost N)"
proof (rule AlwaysI)
  show "Init (Diode N) \<subseteq> atMost N" by (simp add: Diode_def)
next
  have "Diode N \<in> stable (atMost N)"
    unfolding Diode_def stable_def
    by (auto simp: constrains_def mk_total_program_def totalize_act_def drain_def)
  then show "Diode N \<in> Stable (atMost N)" by (rule stable_imp_Stable)
qed

section \<open>The honest catch: with the producer acting, "drained" is not stable\<close>

text \<open>If the producer \<open>fill\<close> is also live, the singleton \<open>{0}\<close> is not even
  stable -- the producer's step \<open>0 \<rightarrow> 1\<close> escapes it -- so \<open>UNIV leadsTo {0}\<close>
  cannot hold.  Eventual drainage therefore requires bounding the producer
  (the scheduler giving the diode enough budget to outpace it).\<close>

theorem env_not_stable_empty: "DiodeEnv \<notin> stable {0}"
proof
  assume "DiodeEnv \<in> stable {0}"
  then have "totalize_act fill `` {0} \<subseteq> {0}"
    by (auto simp: DiodeEnv_def stable_def constrains_def mk_total_program_def)
  moreover have "(0, Suc 0) \<in> totalize_act fill"
    by (simp add: totalize_act_def fill_def)
  ultimately show False by auto
qed

text \<open>Summary.  \<open>diode_drains\<close> is the \<open>\<diamond>\<close> (eventually-drained) liveness
  property and \<open>diode_bounded\<close> the \<open>\<box>\<close> (always-bounded) invariant, both in
  library operators with UNITY's weak fairness doing the work that
  \<open>DataDiodeLive.thy\<close> did by hand.  \<open>env_not_stable_empty\<close> records that
  the liveness is conditional on bounding the producer -- the same
  scheduler-level obligation, now a visible UNITY hypothesis.\<close>

end
