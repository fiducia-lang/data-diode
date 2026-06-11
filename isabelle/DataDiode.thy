theory DataDiode
  imports Main
begin

section \<open>Overview\<close>

text \<open>
  An Isabelle/HOL model of the seL4 Microkit data-diode application, built as a
  comparison with the UPPAAL timed-automata model in \<open>uppaal/DataDiode.xml\<close>
  (GitHub issue #13).

  Following the inductive approach of Paulson, "The Inductive Approach to Verifying
  Cryptographic Protocols" (arXiv:2105.06319), the behaviour of the system is
  formalised as an inductively defined set of traces: a trace is a list of events,
  and the inductive definition \<open>ddiode\<close> below admits exactly those traces
  (paired with the state they reach) that the system can produce.  Security
  properties are then proved by rule induction over this definition, for traces
  of unbounded length, in contrast to UPPAAL, which explores the finite state
  space of the timed-automata network.

  The model mirrors the five UPPAAL templates:

  \<^item> \<open>ExtNetwork\<close>: the external (untrusted) network, which injects packets into
    the outer NIC's receive buffer and observes everything the outer NIC
    transmits (the \<open>observer\<close> field, i.e. the attacker's view);
  \<^item> \<open>OuterEther\<close>: the outer Ethernet driver protection domain;
  \<^item> \<open>DataDiode\<close>: the diode protection domain, which copies packets from the
    outer driver's output buffer to the inner driver's input buffer, and in
    that direction only (matching \<open>ddiode.c\<close>, where the inner-to-outer branch
    is commented out);
  \<^item> \<open>InnerEther\<close>: the inner Ethernet driver protection domain;
  \<^item> \<open>IntNetwork\<close>: the internal (protected) network.

  In the UPPAAL model the chain "network fires irq, driver handles the buffer,
  driver delivers" passes through committed locations and is therefore atomic.
  Here each synchronisation is a separate interleaved step, which only adds
  behaviours; the safety properties proved below therefore also hold for the
  more rigid UPPAAL scheduling.  Buffers guarded by an availability flag
  (\<open>rbd\<close>/\<open>tbd\<close>) are modelled as \<^typ>\<open>'a option\<close>: \<^term>\<open>None\<close> means
  "available / empty", \<^term>\<open>Some p\<close> means "packet \<open>p\<close> pending".
\<close>

section \<open>Packets\<close>

text \<open>MAC addresses and packet types, as in the UPPAAL global declarations
  (\<open>inner_mac = 1\<close>, \<open>outer_mac = 2\<close>, \<open>ext_mac = 3\<close>, \<open>int_mac = 4\<close>).\<close>

datatype mac = InnerMac | OuterMac | ExtMac | IntMac

datatype ptype = IPV4 | DATA | FWD

record pkt =
  dest :: mac
  src  :: mac
  ptyp :: ptype

text \<open>The packets the two networks can inject, exactly as built by the
  \<open>update_rbd\<close> functions of the \<open>ExtNetwork\<close> and \<open>IntNetwork\<close> templates.\<close>

definition ext_rbd :: "ptype \<Rightarrow> pkt" where
  "ext_rbd t = (case t of
      IPV4 \<Rightarrow> \<lparr>dest = OuterMac, src = ExtMac,   ptyp = IPV4\<rparr>
    | DATA \<Rightarrow> \<lparr>dest = ExtMac,   src = OuterMac, ptyp = DATA\<rparr>
    | FWD  \<Rightarrow> \<lparr>dest = InnerMac, src = ExtMac,   ptyp = FWD\<rparr>)"

definition int_rbd :: "ptype \<Rightarrow> pkt" where
  "int_rbd t = (case t of
      IPV4 \<Rightarrow> \<lparr>dest = InnerMac, src = IntMac,   ptyp = IPV4\<rparr>
    | DATA \<Rightarrow> \<lparr>dest = IntMac,   src = InnerMac, ptyp = DATA\<rparr>
    | FWD  \<Rightarrow> \<lparr>dest = ExtMac,   src = InnerMac, ptyp = FWD\<rparr>)"

section \<open>System state\<close>

text \<open>
  One field per shared buffer of the UPPAAL model.  \<open>observer\<close> is the
  \<open>ExtNetwork.observer\<close> attacker variable (the last packet delivered to the
  external network); \<open>delivered\<close> is a ghost history variable recording every
  packet delivered to the internal network (the UPPAAL \<open>IntNetwork\<close> consumes
  \<open>inner_deliver\<close> without storing it).  \<open>i_out_buf\<close> is \<open>InnerEther.out_buf\<close>:
  the inner driver writes internal FWD packets there and signals \<open>inner_out\<close>,
  but no process listens to that channel.  The buffer is a sink, which is
  precisely the data-diode property.
\<close>

record state =
  outer_rbd     :: "pkt option"  \<comment> \<open>outer NIC receive buffer (written by ext network)\<close>
  outer_tbd     :: "pkt option"  \<comment> \<open>outer NIC transmit buffer (read by ext network)\<close>
  outer_out_buf :: "pkt option"  \<comment> \<open>OuterEther to DataDiode shared buffer\<close>
  inner_in_buf  :: "pkt option"  \<comment> \<open>DataDiode to InnerEther shared buffer\<close>
  inner_rbd     :: "pkt option"  \<comment> \<open>inner NIC receive buffer (written by int network)\<close>
  inner_tbd     :: "pkt option"  \<comment> \<open>inner NIC transmit buffer (read by int network)\<close>
  i_out_buf     :: "pkt option"  \<comment> \<open>InnerEther.out_buf: written, never read (sink)\<close>
  observer      :: "pkt option"  \<comment> \<open>attacker's view: last packet seen on the ext side\<close>
  delivered     :: "pkt list"    \<comment> \<open>ghost: packets delivered to the internal network\<close>

definition init_state :: state where
  "init_state =
     \<lparr>outer_rbd = None, outer_tbd = None, outer_out_buf = None,
      inner_in_buf = None, inner_rbd = None, inner_tbd = None,
      i_out_buf = None, observer = None, delivered = []\<rparr>"

section \<open>Events and the transition relation\<close>

text \<open>One event per synchronisation of the UPPAAL model.  The two deliver
  events carry the delivered packet so that trace-level (LTL-style)
  properties can be stated over event histories.\<close>

datatype event =
    ExtInject ptype      \<comment> \<open>ExtNetwork: \<open>update_rbd(t)\<close> + \<open>outer_irq!\<close>\<close>
  | OuterHandle          \<comment> \<open>OuterEther: \<open>handle_eth\<close> branch on \<open>outer_rbd\<close>\<close>
  | OuterDeliver pkt     \<comment> \<open>OuterEther \<open>send_pkt\<close>: \<open>outer_deliver!\<close>, attacker observes\<close>
  | DiodeTransfer        \<comment> \<open>DataDiode: \<open>outer_out?\<close> \<open>transfer()\<close> \<open>inner_in!\<close>\<close>
  | InnerInput           \<comment> \<open>InnerEther: \<open>inner_in?\<close> \<open>forward_pkt()\<close>\<close>
  | InnerDeliver pkt     \<comment> \<open>InnerEther \<open>send_pkt\<close>: \<open>inner_deliver!\<close> to int network\<close>
  | IntInject ptype      \<comment> \<open>IntNetwork: \<open>update_rbd(t)\<close> + \<open>inner_irq!\<close>\<close>
  | InnerHandle          \<comment> \<open>InnerEther: \<open>handle_eth\<close> branch on \<open>inner_rbd\<close>\<close>

inductive step :: "state \<Rightarrow> event \<Rightarrow> state \<Rightarrow> bool" where

  \<comment> \<open>External network injects a packet (guard: \<open>outer_rbd_avail\<close>).\<close>
  ext_inject:
    "outer_rbd s = None \<Longrightarrow>
     step s (ExtInject t) (s\<lparr>outer_rbd := Some (ext_rbd t)\<rparr>)"

  \<comment> \<open>OuterEther \<open>reply_ip\<close>: answer an IPV4 request addressed to this NIC.\<close>
| outer_handle_ip:
    "\<lbrakk>outer_rbd s = Some p; dest p = OuterMac; ptyp p = IPV4\<rbrakk> \<Longrightarrow>
     step s OuterHandle
       (s\<lparr>outer_rbd := None,
          outer_tbd := Some \<lparr>dest = src p, src = OuterMac, ptyp = IPV4\<rparr>\<rparr>)"

  \<comment> \<open>OuterEther \<open>update_in_buf\<close> + \<open>reply_data\<close>.\<close>
| outer_handle_data:
    "\<lbrakk>outer_rbd s = Some p; dest p \<noteq> OuterMac; ptyp p = DATA\<rbrakk> \<Longrightarrow>
     step s OuterHandle
       (s\<lparr>outer_rbd := None,
          outer_tbd := Some \<lparr>dest = src p, src = OuterMac, ptyp = DATA\<rparr>\<rparr>)"

  \<comment> \<open>OuterEther \<open>update_out_buf\<close> + \<open>outer_out!\<close>: hand a FWD packet to the diode.\<close>
| outer_handle_fwd:
    "\<lbrakk>outer_rbd s = Some p; dest p \<noteq> OuterMac; ptyp p = FWD\<rbrakk> \<Longrightarrow>
     step s OuterHandle (s\<lparr>outer_rbd := None, outer_out_buf := Some p\<rparr>)"

  \<comment> \<open>\<open>outer_deliver!\<close>: the external network (attacker) observes the transmit buffer.\<close>
| outer_deliver:
    "outer_tbd s = Some p \<Longrightarrow>
     step s (OuterDeliver p) (s\<lparr>outer_tbd := None, observer := Some p\<rparr>)"

  \<comment> \<open>DataDiode \<open>transfer()\<close>: copy outer output to inner input.  This is the only
     rule that crosses the diode, and it goes outer to inner.\<close>
| diode_transfer:
    "outer_out_buf s = Some p \<Longrightarrow>
     step s DiodeTransfer (s\<lparr>outer_out_buf := None, inner_in_buf := Some p\<rparr>)"

  \<comment> \<open>InnerEther \<open>forward_pkt()\<close> on \<open>inner_in?\<close>.\<close>
| inner_input:
    "inner_in_buf s = Some p \<Longrightarrow>
     step s InnerInput (s\<lparr>inner_in_buf := None, inner_tbd := Some p\<rparr>)"

  \<comment> \<open>\<open>inner_deliver!\<close>: deliver to the internal network.\<close>
| inner_deliver:
    "inner_tbd s = Some p \<Longrightarrow>
     step s (InnerDeliver p) (s\<lparr>inner_tbd := None, delivered := p # delivered s\<rparr>)"

  \<comment> \<open>Internal network injects a packet (guard: \<open>inner_rbd_avail\<close>).\<close>
| int_inject:
    "inner_rbd s = None \<Longrightarrow>
     step s (IntInject t) (s\<lparr>inner_rbd := Some (int_rbd t)\<rparr>)"

  \<comment> \<open>InnerEther \<open>reply_ip\<close>.\<close>
| inner_handle_ip:
    "\<lbrakk>inner_rbd s = Some p; dest p = InnerMac; ptyp p = IPV4\<rbrakk> \<Longrightarrow>
     step s InnerHandle
       (s\<lparr>inner_rbd := None,
          inner_tbd := Some \<lparr>dest = src p, src = InnerMac, ptyp = IPV4\<rparr>\<rparr>)"

  \<comment> \<open>InnerEther \<open>update_in_buf\<close> + \<open>reply_data\<close>.\<close>
| inner_handle_data:
    "\<lbrakk>inner_rbd s = Some p; dest p \<noteq> InnerMac; ptyp p = DATA\<rbrakk> \<Longrightarrow>
     step s InnerHandle
       (s\<lparr>inner_rbd := None,
          inner_tbd := Some \<lparr>dest = src p, src = InnerMac, ptyp = DATA\<rparr>\<rparr>)"

  \<comment> \<open>InnerEther \<open>update_out_buf\<close> + \<open>inner_out!\<close>: an internal FWD packet is written
     to \<open>out_buf\<close>.  Nobody receives \<open>inner_out\<close> (the diode has no inner-to-outer
     branch), so the packet goes no further.\<close>
| inner_handle_fwd:
    "\<lbrakk>inner_rbd s = Some p; dest p \<noteq> InnerMac; ptyp p = FWD\<rbrakk> \<Longrightarrow>
     step s InnerHandle (s\<lparr>inner_rbd := None, i_out_buf := Some p\<rparr>)"

section \<open>Traces, inductively\<close>

text \<open>Paulson-style: the set of possible traces is defined inductively.
  \<^term>\<open>ddiode evs s\<close> holds iff the event history \<open>evs\<close> is a possible run of
  the system ending in state \<open>s\<close>.\<close>

inductive ddiode :: "event list \<Rightarrow> state \<Rightarrow> bool" where
  init:  "ddiode [] init_state"
| trans: "\<lbrakk>ddiode evs s; step s e s'\<rbrakk> \<Longrightarrow> ddiode (evs @ [e]) s'"

section \<open>The secrecy invariant\<close>

text \<open>
  The inductive invariant.  Reading it as a flow lattice: everything on the
  external side of the diode (\<open>outer_rbd\<close>, \<open>outer_tbd\<close>, \<open>observer\<close>) only ever
  carries packets stamped by the external network or the outer driver, never
  by an inner component, while the packets that cross the diode
  (\<open>outer_out_buf\<close>, \<open>inner_in_buf\<close>) are exactly the external FWD packets.
\<close>

definition invar :: "state \<Rightarrow> bool" where
  "invar s \<equiv>
     (\<forall>p. outer_rbd s = Some p \<longrightarrow>
            src p \<in> {ExtMac, OuterMac} \<and> (ptyp p = FWD \<longrightarrow> src p = ExtMac)) \<and>
     (\<forall>p. outer_tbd s = Some p \<longrightarrow> src p = OuterMac) \<and>
     (\<forall>p. observer s = Some p \<longrightarrow> src p = OuterMac) \<and>
     (\<forall>p. outer_out_buf s = Some p \<longrightarrow> src p = ExtMac) \<and>
     (\<forall>p. inner_in_buf s = Some p \<longrightarrow> src p = ExtMac) \<and>
     (\<forall>p. inner_tbd s = Some p \<longrightarrow> src p \<in> {ExtMac, InnerMac}) \<and>
     (\<forall>p \<in> set (delivered s). src p \<in> {ExtMac, InnerMac})"

lemma init_invar: "invar init_state"
  by (simp add: invar_def init_state_def)

lemma step_invar: "step s e s' \<Longrightarrow> invar s \<Longrightarrow> invar s'"
  by (induction rule: step.induct)
     (auto simp: invar_def ext_rbd_def int_rbd_def split: ptype.splits)

lemma ddiode_invar: "ddiode evs s \<Longrightarrow> invar s"
  by (induction rule: ddiode.induct) (auto intro: init_invar step_invar)

section \<open>Secrecy of the internal network\<close>

text \<open>State-level secrecy: whatever the attacker has observed was stamped by
  the outer driver itself.\<close>

theorem observer_only_outer:
  "ddiode evs s \<Longrightarrow> observer s = Some p \<Longrightarrow> src p = OuterMac"
  using ddiode_invar unfolding invar_def by blast

text \<open>The exact counterpart of the UPPAAL query
  \<open>E<> ExtNetwork.observer.src == InnerEther.mac\<close>, which UPPAAL reports as
  "not satisfied".  Here it is a theorem about all traces of unbounded
  length, not the result of a finite-state search.\<close>

theorem uppaal_query_unsatisfiable:
  "\<nexists>evs s p. ddiode evs s \<and> observer s = Some p \<and> src p = InnerMac"
  using observer_only_outer by fastforce

text \<open>Strengthening: no packet originating anywhere behind the diode (inner
  driver or internal network) is ever observable outside.\<close>

corollary no_inner_observation:
  "ddiode evs s \<Longrightarrow> observer s = Some p \<Longrightarrow>
   src p \<noteq> InnerMac \<and> src p \<noteq> IntMac"
  by (drule (1) observer_only_outer) simp

text \<open>Trace-level secrecy, in the spirit of the LTL property
  "always (observed implies src is not inner)" from \<open>properties.md\<close>: at every
  point of every trace, every packet ever delivered to the external network
  was stamped by the outer driver.\<close>

theorem outer_deliveries_safe:
  assumes "ddiode evs s" and "OuterDeliver p \<in> set evs"
  shows "src p = OuterMac"
  using assms
proof (induction rule: ddiode.induct)
  case init then show ?case by simp
next
  case (trans evs s e s')
  show ?case
  proof (cases "OuterDeliver p \<in> set evs")
    case True with trans.IH show ?thesis by simp
  next
    case False
    with trans.prems have "e = OuterDeliver p" by auto
    with \<open>step s e s'\<close> have "outer_tbd s = Some p" by (auto elim: step.cases)
    with ddiode_invar[OF \<open>ddiode evs s\<close>] show ?thesis
      unfolding invar_def by blast
  qed
qed

text \<open>The mirror property on the inner side: the internal network only ever
  receives packets forwarded from the external network or replies stamped by
  the inner driver.\<close>

theorem inner_deliveries_safe:
  assumes "ddiode evs s" and "InnerDeliver p \<in> set evs"
  shows "src p \<in> {ExtMac, InnerMac}"
  using assms
proof (induction rule: ddiode.induct)
  case init then show ?case by simp
next
  case (trans evs s e s')
  show ?case
  proof (cases "InnerDeliver p \<in> set evs")
    case True with trans.IH show ?thesis by simp
  next
    case False
    with trans.prems have "e = InnerDeliver p" by auto
    with \<open>step s e s'\<close> have "inner_tbd s = Some p" by (auto elim: step.cases)
    with ddiode_invar[OF \<open>ddiode evs s\<close>] show ?thesis
      unfolding invar_def by blast
  qed
qed

section \<open>Noninterference\<close>

text \<open>
  A property UPPAAL cannot state as a single reachability query: the external
  view of the system is a function of the external-side events alone.  In the
  style of Goguen-Meseguer noninterference, deleting ("purging") all
  diode-internal and internal-network events from a trace yields another
  possible trace with the same external view.  So internal activity can
  influence neither the attacker's observations nor the outer driver's
  behaviour: there is no information channel, not even a blocking or
  backpressure channel, from inside to outside.
\<close>

fun ext_event :: "event \<Rightarrow> bool" where
  "ext_event (ExtInject t) = True"
| "ext_event OuterHandle = True"
| "ext_event (OuterDeliver p) = True"
| "ext_event _ = False"

text \<open>The attacker-visible part of the state: everything the external network
  can read or that determines the outer driver's behaviour.\<close>

definition lview :: "state \<Rightarrow> pkt option \<times> pkt option \<times> pkt option" where
  "lview s = (observer s, outer_rbd s, outer_tbd s)"

text \<open>Unwinding condition 1: non-external events do not change the external view.\<close>

lemma high_invisible:
  assumes "step s e s'" and "\<not> ext_event e"
  shows "lview s' = lview s"
  using assms by cases (simp_all add: lview_def)

text \<open>Unwinding condition 2: external events are enabled, and act, uniformly on
  view-equal states.\<close>

lemma low_sim:
  assumes st: "step s e s'" and low: "ext_event e" and eq: "lview t = lview s"
  shows "\<exists>t'. step t e t' \<and> lview t' = lview s'"
proof -
  from eq have v[simp]: "observer t = observer s" "outer_rbd t = outer_rbd s"
    "outer_tbd t = outer_tbd s"
    by (simp_all add: lview_def)
  from st show ?thesis
  proof cases
    case (ext_inject ty)
    then have "step t (ExtInject ty) (t\<lparr>outer_rbd := Some (ext_rbd ty)\<rparr>)"
      by (intro step.ext_inject) simp
    with ext_inject show ?thesis by (auto simp: lview_def)
  next
    case (outer_handle_ip p)
    then have "step t OuterHandle (t\<lparr>outer_rbd := None,
        outer_tbd := Some \<lparr>dest = src p, src = OuterMac, ptyp = IPV4\<rparr>\<rparr>)"
      by (intro step.outer_handle_ip) simp_all
    with outer_handle_ip show ?thesis by (auto simp: lview_def)
  next
    case (outer_handle_data p)
    then have "step t OuterHandle (t\<lparr>outer_rbd := None,
        outer_tbd := Some \<lparr>dest = src p, src = OuterMac, ptyp = DATA\<rparr>\<rparr>)"
      by (intro step.outer_handle_data) simp_all
    with outer_handle_data show ?thesis by (auto simp: lview_def)
  next
    case (outer_handle_fwd p)
    then have "step t OuterHandle (t\<lparr>outer_rbd := None, outer_out_buf := Some p\<rparr>)"
      by (intro step.outer_handle_fwd) simp_all
    with outer_handle_fwd show ?thesis by (auto simp: lview_def)
  next
    case (outer_deliver p)
    then have "step t (OuterDeliver p) (t\<lparr>outer_tbd := None, observer := Some p\<rparr>)"
      by (intro step.outer_deliver) simp
    with outer_deliver show ?thesis by (auto simp: lview_def)
  qed (use low in simp_all)
qed

theorem noninterference:
  assumes "ddiode evs s"
  shows "\<exists>t. ddiode (filter ext_event evs) t \<and> lview t = lview s"
  using assms
proof (induction rule: ddiode.induct)
  case init
  then show ?case by (auto intro: ddiode.init)
next
  case (trans evs s e s')
  from trans.IH obtain t where t: "ddiode (filter ext_event evs) t" "lview t = lview s"
    by blast
  show ?case
  proof (cases "ext_event e")
    case False
    then have "filter ext_event (evs @ [e]) = filter ext_event evs" by simp
    moreover from high_invisible[OF \<open>step s e s'\<close> False]
    have "lview s' = lview s" .
    ultimately show ?thesis using t by auto
  next
    case True
    from low_sim[OF \<open>step s e s'\<close> True t(2)]
    obtain t' where t': "step t e t'" "lview t' = lview s'" by blast
    from ddiode.trans[OF t(1) t'(1)] t'(2) True show ?thesis by auto
  qed
qed

corollary observer_independent_of_internal:
  "ddiode evs s \<Longrightarrow>
   \<exists>t. ddiode (filter ext_event evs) t \<and> observer t = observer s"
  by (drule noninterference) (auto simp: lview_def)

section \<open>Sanity: the diode does let traffic through, inward\<close>

text \<open>The secrecy theorems would hold vacuously of a model in which nothing
  moves.  The following witnesses show the model is live: an external FWD
  packet really traverses the diode and reaches the internal network, and the
  attacker really can observe outer-driver replies.\<close>

lemma ext_packet_reaches_internal:
  "\<exists>evs s. ddiode evs s \<and>
     \<lparr>dest = InnerMac, src = ExtMac, ptyp = FWD\<rparr> \<in> set (delivered s)"
proof -
  let ?p = "\<lparr>dest = InnerMac, src = ExtMac, ptyp = FWD\<rparr>"
  let ?s1 = "init_state\<lparr>outer_rbd := Some (ext_rbd FWD)\<rparr>"
  have e1: "step init_state (ExtInject FWD) ?s1"
    by (rule step.ext_inject) (simp add: init_state_def)
  have d1: "ddiode [ExtInject FWD] ?s1"
    using ddiode.trans[OF ddiode.init e1] by simp
  let ?s2 = "?s1\<lparr>outer_rbd := None, outer_out_buf := Some ?p\<rparr>"
  have e2: "step ?s1 OuterHandle ?s2"
    by (rule step.outer_handle_fwd) (simp_all add: ext_rbd_def)
  have d2: "ddiode [ExtInject FWD, OuterHandle] ?s2"
    using ddiode.trans[OF d1 e2] by simp
  let ?s3 = "?s2\<lparr>outer_out_buf := None, inner_in_buf := Some ?p\<rparr>"
  have e3: "step ?s2 DiodeTransfer ?s3"
    by (rule step.diode_transfer) simp
  have d3: "ddiode [ExtInject FWD, OuterHandle, DiodeTransfer] ?s3"
    using ddiode.trans[OF d2 e3] by simp
  let ?s4 = "?s3\<lparr>inner_in_buf := None, inner_tbd := Some ?p\<rparr>"
  have e4: "step ?s3 InnerInput ?s4"
    by (rule step.inner_input) simp
  have d4: "ddiode [ExtInject FWD, OuterHandle, DiodeTransfer, InnerInput] ?s4"
    using ddiode.trans[OF d3 e4] by simp
  let ?s5 = "?s4\<lparr>inner_tbd := None, delivered := ?p # delivered ?s4\<rparr>"
  have e5: "step ?s4 (InnerDeliver ?p) ?s5"
    by (rule step.inner_deliver) simp
  have d5: "ddiode [ExtInject FWD, OuterHandle, DiodeTransfer, InnerInput,
                    InnerDeliver ?p] ?s5"
    using ddiode.trans[OF d4 e5] by simp
  moreover have "?p \<in> set (delivered ?s5)" by simp
  ultimately show ?thesis by blast
qed

lemma attacker_observes_replies:
  "\<exists>evs s. ddiode evs s \<and>
     observer s = Some \<lparr>dest = ExtMac, src = OuterMac, ptyp = IPV4\<rparr>"
proof -
  let ?r = "\<lparr>dest = ExtMac, src = OuterMac, ptyp = IPV4\<rparr>"
  let ?s1 = "init_state\<lparr>outer_rbd := Some (ext_rbd IPV4)\<rparr>"
  have e1: "step init_state (ExtInject IPV4) ?s1"
    by (rule step.ext_inject) (simp add: init_state_def)
  have d1: "ddiode [ExtInject IPV4] ?s1"
    using ddiode.trans[OF ddiode.init e1] by simp
  let ?s2 = "?s1\<lparr>outer_rbd := None, outer_tbd := Some ?r\<rparr>"
  have e2: "step ?s1 OuterHandle ?s2"
    using step.outer_handle_ip[of ?s1 "ext_rbd IPV4"]
    by (simp add: ext_rbd_def)
  have d2: "ddiode [ExtInject IPV4, OuterHandle] ?s2"
    using ddiode.trans[OF d1 e2] by simp
  let ?s3 = "?s2\<lparr>outer_tbd := None, observer := Some ?r\<rparr>"
  have e3: "step ?s2 (OuterDeliver ?r) ?s3"
    by (rule step.outer_deliver) simp
  have d3: "ddiode [ExtInject IPV4, OuterHandle, OuterDeliver ?r] ?s3"
    using ddiode.trans[OF d2 e3] by simp
  moreover have "observer ?s3 = Some ?r" by simp
  ultimately show ?thesis by blast
qed

end
