theory DataDiodeImpl
  imports Main
begin

section \<open>Overview\<close>

text \<open>
  An implementation-level Isabelle/HOL model of the data-diode application,
  derived directly from the sources:

  \<^item> \<open>datadiode.system\<close> -- the Microkit system description (SDF): protection
    domains, memory-region mappings, channels;
  \<^item> \<open>ddiode.c\<close>        -- the diode protection domain (the code we verify);
  \<^item> \<open>include/util.h\<close>  -- the shared channel-buffer layout
    (\<open>BUFFER_SIZE = 2K\<close>, \<open>BUFFER_MAX = 1024\<close>, \<open>struct buffer_descriptor\<close>);
  \<^item> \<open>eth.c\<close>           -- reviewed to confirm the buffer protocol
    (produce: \<open>flags := 1\<close>, consume: \<open>flags := 0\<close>), but deliberately NOT
    trusted: the driver protection domains are modelled as adversaries.

  Verification posture: the trusted computing base for the diode property is
  \<open>ddiode.c\<close> plus the SDF.  The Ethernet drivers \<open>eth_outer\<close>, \<open>eth_inner\<close> and
  the \<open>simulate\<close> PD are modelled as arbitrary (adversarial) programs that may,
  at any time, rewrite exactly the memory regions the SDF maps into them and
  signal exactly the channels the SDF gives them.  Every confidentiality
  theorem below therefore holds even if \<open>eth.c\<close> is buggy or malicious.

  Modelling assumptions (documented, not proved):

  \<^item> Memory accesses are sequentially consistent; a handler activation is
    modelled as a single atomic transition.  The number of loop iterations a
    \<open>ddiode\<close> activation executes is a free parameter of the transition (the
    \<open>fuel\<close> in the \<open>DiodeRun\<close> label), so every prefix of the drain loop is a
    reachable state; this also approximates preemption (\<open>eth_inner\<close> runs at
    priority 199, above \<open>ddiode\<close> at 100).
  \<^item> Microkit zero-initialises memory regions (initial state below).
  \<^item> Notifications are modelled as a pending set per (PD, channel id); Microkit
    coalesces signals, and so does a set.

  Findings are stated as theorems and summarised at the end of the theory.
\<close>

section \<open>Part 1: The system description (datadiode.system)\<close>

text \<open>Protection domains and memory regions, transcribed from the SDF.  The
  commented-out \<open>gpt\<close> PD and its two regions are omitted.  All mappings in
  the SDF carry \<open>perms="rw"\<close>, so a mapping relation (without a permission
  component) is faithful.\<close>

datatype pd = EthOuter | DDiode | EthInner | Simulate

datatype mr =
    RingBufferOuter | RingBufferInner   \<comment> \<open>NIC descriptor rings\<close>
  | PacketBufferOuter | PacketBufferInner
  | Eth0 | Eth1                          \<comment> \<open>NIC device registers\<close>
  | EthClk                               \<comment> \<open>clock MMIO, phys 0x5b200000\<close>
  | EthOuterOutput | EthOuterInput       \<comment> \<open>channel buffers, outer side\<close>
  | EthInnerOutput | EthInnerInput       \<comment> \<open>channel buffers, inner side\<close>

fun pd_maps :: "pd \<Rightarrow> mr set" where
  "pd_maps EthOuter =
     {RingBufferOuter, PacketBufferOuter, Eth0, EthClk,
      EthOuterOutput, EthOuterInput}"
| "pd_maps DDiode = {EthOuterOutput, EthInnerInput}"
| "pd_maps EthInner =
     {RingBufferInner, PacketBufferInner, Eth1, EthClk,
      EthInnerOutput, EthInnerInput}"
| "pd_maps Simulate = {EthOuterInput, RingBufferOuter, PacketBufferOuter}"

text \<open>Channels (unordered, with the channel ids at each end as in the SDF):
  \<open>eth_outer.1 -- ddiode.1\<close>, \<open>eth_inner.2 -- ddiode.2\<close>,
  \<open>simulate.1 -- eth_outer.2\<close>, \<open>simulate.2 -- eth_outer.4\<close>.\<close>

definition chans :: "(pd \<times> pd) set" where
  "chans = {(EthOuter, DDiode), (EthInner, DDiode),
            (Simulate, EthOuter), (Simulate, EthOuter)}"

text \<open>The external side of the system is \<open>eth_outer\<close> and \<open>simulate\<close> (both
  reachable from the untrusted network); the internal side is \<open>eth_inner\<close>.\<close>

definition outer_side :: "pd set" where "outer_side = {EthOuter, Simulate}"

subsection \<open>Structural theorems about the SDF\<close>

text \<open>FINDING 1.  The two driver PDs share a writable memory region: the
  clock MMIO page \<open>eth_clk\<close> is mapped rw into both \<open>eth_outer\<close> and
  \<open>eth_inner\<close>.  Every other region they share is empty.  Hence seL4-level
  isolation between the two network sides does NOT hold by construction: it
  additionally requires trusting both instances of \<open>eth.c\<close> to use the clock
  registers without encoding information (or splitting/read-onlying the
  mapping).  Everything in Part 2 models this region (\<open>clk\<close>) as writable by
  both adversaries, so no Part-2 theorem silently assumes it away.\<close>

theorem finding1_clk_shared:
  "p \<in> outer_side \<Longrightarrow> pd_maps p \<inter> pd_maps EthInner \<subseteq> {EthClk}"
  by (auto simp: outer_side_def)

theorem clk_is_shared:
  "EthClk \<in> pd_maps EthOuter \<inter> pd_maps EthInner"
  by simp

text \<open>The diode PD touches exactly the two channel buffers; it has no device,
  ring, or clock access.\<close>

theorem diode_minimal_mappings:
  "pd_maps DDiode = {EthOuterOutput, EthInnerInput}"
  by simp

text \<open>The structural diode, part (a): traffic captured from the internal
  network is written by \<open>eth_inner\<close> (\<open>eth.c\<close> \<open>handle_rx\<close>, pass-through case)
  into \<open>eth_inner_output\<close> -- and no other PD maps that region.  Whatever the
  inner driver captures is unreadable outside the inner side.  (Consistently,
  \<open>eth_inner\<close>'s \<open>OUTPUT_CH = 1\<close> is not wired to any channel in the SDF.)\<close>

theorem finding0_inner_output_private:
  "EthInnerOutput \<in> pd_maps p \<longleftrightarrow> p = EthInner"
  by (cases p) auto

text \<open>The structural diode, part (b): apart from the clock page of Finding 1,
  the only regions shared between an outer-side PD and any PD that can reach
  the inner side are the two buffers mapped by \<open>ddiode\<close>; and there is no
  channel between the outer side and \<open>eth_inner\<close>.  All inter-side interaction
  is mediated by the \<open>ddiode\<close> PD (verified in Part 2) or by \<open>eth_clk\<close>
  (Finding 1).\<close>

theorem no_outer_inner_channel:
  "p \<in> outer_side \<Longrightarrow> (p, EthInner) \<notin> chans \<and> (EthInner, p) \<notin> chans"
  by (auto simp: chans_def outer_side_def)

theorem outer_diode_interface:
  "pd_maps EthOuter \<inter> pd_maps DDiode = {EthOuterOutput}"
  "pd_maps EthInner \<inter> pd_maps DDiode = {EthInnerInput}"
  "pd_maps Simulate \<inter> pd_maps DDiode = {}"
  by auto

section \<open>Part 2: The behaviour of ddiode.c\<close>

subsection \<open>Channel buffers (include/util.h)\<close>

text \<open>\<open>BUFFER_MAX = 1024\<close> slots of \<open>BUFFER_SIZE = 2K\<close>; each slot starts with a
  \<open>struct buffer_descriptor { uint16_t data_length; uint16_t flags; }\<close> and
  carries its payload at \<open>DATA_OFFSET\<close>.  A slot is modelled with its payload
  area as a byte function; \<open>mycpy\<close> copies exactly \<open>data_length\<close> bytes, so a
  copy overlays a prefix and leaves residual bytes of the destination slot
  unchanged -- the model keeps that faithfully.\<close>

definition BUFFER_MAX :: nat where "BUFFER_MAX = 1024"

record slot =
  slot_len   :: nat            \<comment> \<open>data_length\<close>
  slot_flags :: nat            \<comment> \<open>flags: code writes only 0 / 1\<close>
  slot_data  :: "nat \<Rightarrow> nat"   \<comment> \<open>payload bytes at DATA_OFFSET\<close>

definition copy_bytes :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat)" where
  "copy_bytes n src dst = (\<lambda>i. if i < n then src i else dst i)"

definition zero_slot :: slot where
  "zero_slot = \<lparr>slot_len = 0, slot_flags = 0, slot_data = (\<lambda>_. 0)\<rparr>"

subsection \<open>Global state\<close>

text \<open>One field per memory region (or group of regions private to one side)
  plus the two static index variables of \<open>ddiode.c\<close> and the pending
  notifications.  \<open>outer_rest\<close> abstracts every region only outer-side PDs map
  (\<open>eth0\<close>, outer rings, \<open>eth_outer_input\<close>); \<open>inner_rest\<close> likewise for the
  inner side; \<open>clk\<close> is the shared clock page of Finding 1.  Their contents
  are abstract values because the adversaries may write anything to them.\<close>

record state =
  outer_out  :: "nat \<Rightarrow> slot"   \<comment> \<open>MR eth_outer_output (mapped: eth_outer, ddiode)\<close>
  inner_in   :: "nat \<Rightarrow> slot"   \<comment> \<open>MR eth_inner_input (mapped: ddiode, eth_inner)\<close>
  dd_oo_idx  :: nat             \<comment> \<open>ddiode.c outer_output_index\<close>
  dd_ii_idx  :: nat             \<comment> \<open>ddiode.c inner_input_index\<close>
  pend       :: "(pd \<times> nat) set" \<comment> \<open>pending notifications (PD, channel id)\<close>
  outer_rest :: nat             \<comment> \<open>all other outer-side regions, abstracted\<close>
  inner_rest :: nat             \<comment> \<open>all other inner-side regions, abstracted\<close>
  clk        :: nat             \<comment> \<open>MR eth_clk, shared by both drivers\<close>

definition init_state :: state where
  "init_state =
     \<lparr>outer_out = (\<lambda>_. zero_slot), inner_in = (\<lambda>_. zero_slot),
      dd_oo_idx = 0, dd_ii_idx = 0, pend = {},
      outer_rest = 0, inner_rest = 0, clk = 0\<rparr>"

subsection \<open>The drain loop of ddiode.c (notified, case OUTER_OUTPUT_CH)\<close>

text \<open>A transcription of \<open>ddiode.c\<close> lines 66--100.  The two auxiliary
  functions are the loop body's two memory effects:

  \<^item> \<open>write_dst bd s\<close>: \<open>obd->data_length = bd->data_length;
    mycpy(opkt, pkt, bd->data_length); obd->flags = 1;
    microkit_notify(INNER_INPUT_CH); inner_input_index++ (mod BUFFER_MAX)\<close>;
  \<^item> \<open>consume_src j s\<close>: \<open>bd->flags = 0\<close> -- note that the C code performs this
    through the \<open>bd\<close> pointer taken BEFORE \<open>outer_output_index\<close> was advanced,
    hence the explicit index argument \<open>j\<close>.

  The loop structure is exactly the C control flow: stop when the source slot
  is empty (\<open>bd->flags == 0\<close>); otherwise advance the read index; if the
  destination slot is occupied (\<open>obd->flags == 1\<close>), print and break -- WITHOUT
  clearing the source flag (this is Finding 3); otherwise copy, flag, notify,
  clear the source flag, and continue.\<close>

definition write_dst :: "slot \<Rightarrow> state \<Rightarrow> state" where
  "write_dst bd s =
     s\<lparr>inner_in := (inner_in s)(dd_ii_idx s :=
          \<lparr>slot_len = slot_len bd, slot_flags = 1,
           slot_data = copy_bytes (slot_len bd) (slot_data bd)
                         (slot_data (inner_in s (dd_ii_idx s)))\<rparr>),
       pend := insert (EthInner, 2) (pend s),
       dd_ii_idx := Suc (dd_ii_idx s) mod BUFFER_MAX\<rparr>"

definition consume_src :: "nat \<Rightarrow> state \<Rightarrow> state" where
  "consume_src j s =
     s\<lparr>outer_out := (outer_out s)(j := (outer_out s j)\<lparr>slot_flags := 0\<rparr>)\<rparr>"

fun dd_loop :: "nat \<Rightarrow> state \<Rightarrow> state" where
  "dd_loop 0 s = s"
| "dd_loop (Suc n) s =
     (if slot_flags (outer_out s (dd_oo_idx s)) = 0 then s
      else if slot_flags (inner_in s (dd_ii_idx s)) = 1
      then s\<lparr>dd_oo_idx := Suc (dd_oo_idx s) mod BUFFER_MAX\<rparr>
      else dd_loop n
             (consume_src (dd_oo_idx s)
               (write_dst (outer_out s (dd_oo_idx s))
                 (s\<lparr>dd_oo_idx := Suc (dd_oo_idx s) mod BUFFER_MAX\<rparr>))))"

subsection \<open>System transitions\<close>

text \<open>Labels.  The adversarial driver steps carry the values they write as
  label data (so that the noninterference statements can quantify over and
  compare environment behaviours); they may write exactly the SDF-mapped
  regions of Part 1 and signal exactly their SDF channel into \<open>ddiode\<close>.
  \<open>DiodeRun c f\<close> is an activation of \<open>ddiode.c notified(c)\<close> executing at most
  \<open>f\<close> loop iterations (\<open>f\<close> is a schedule choice, see the assumptions above).
  The \<open>simulate\<close> PD maps only outer-side regions, so its steps are subsumed
  by \<open>OuterAct\<close>.\<close>

datatype label =
    OuterAct "nat \<Rightarrow> slot" nat nat bool
      \<comment> \<open>new eth_outer_output, new outer_rest, new clk, signal ddiode ch 1?\<close>
  | InnerAct "nat \<Rightarrow> slot" nat nat bool
      \<comment> \<open>new eth_inner_input, new inner_rest, new clk, signal ddiode ch 2?\<close>
  | DiodeRun nat nat
      \<comment> \<open>ddiode notified(channel), with iteration bound (schedule choice)\<close>

inductive step :: "state \<Rightarrow> label \<Rightarrow> state \<Rightarrow> bool" where

  \<comment> \<open>eth_outer / simulate / the external network: may rewrite the regions
     they map (eth_outer_output, outer-private regions, eth_clk) and signal
     channel 1 of ddiode.  Completely arbitrary otherwise.\<close>
  outer_act:
    "step s (OuterAct oo orest c sig)
       (s\<lparr>outer_out := oo, outer_rest := orest, clk := c,
          pend := pend s \<union> (if sig then {(DDiode, 1)} else {})\<rparr>)"

  \<comment> \<open>eth_inner / the internal network: may rewrite eth_inner_input,
     inner-private regions and eth_clk, and signal channel 2 of ddiode.\<close>
| inner_act:
    "step s (InnerAct ii irest c sig)
       (s\<lparr>inner_in := ii, inner_rest := irest, clk := c,
          pend := pend s \<union> (if sig then {(DDiode, 2)} else {})\<rparr>)"

  \<comment> \<open>ddiode.c notified(OUTER_OUTPUT_CH): run the drain loop.\<close>
| diode_run1:
    "(DDiode, 1) \<in> pend s \<Longrightarrow>
     step s (DiodeRun 1 f) (dd_loop f (s\<lparr>pend := pend s - {(DDiode, 1)}\<rparr>))"

  \<comment> \<open>ddiode.c notified(INNER_INPUT_CH): the handler body is commented out in
     ddiode.c -- the notification is consumed with no memory effect.\<close>
| diode_run2:
    "(DDiode, 2) \<in> pend s \<Longrightarrow>
     step s (DiodeRun 2 f) (s\<lparr>pend := pend s - {(DDiode, 2)}\<rparr>)"

inductive run :: "state \<Rightarrow> label list \<Rightarrow> state \<Rightarrow> bool" where
  run_nil:  "run s [] s"
| run_step: "step s l s1 \<Longrightarrow> run s1 ls s2 \<Longrightarrow> run s (l # ls) s2"

inductive_cases run_nilE [elim!]: "run s [] s'"
inductive_cases run_consE [elim!]: "run s (l # ls) s'"

lemma step_outer_dest:
  "step s (OuterAct oo orest c sig) s' \<Longrightarrow>
   s' = s\<lparr>outer_out := oo, outer_rest := orest, clk := c,
          pend := pend s \<union> (if sig then {(DDiode, 1)} else {})\<rparr>"
  by (cases rule: step.cases) auto

lemma step_inner_dest:
  "step s (InnerAct ii irest c sig) s' \<Longrightarrow>
   s' = s\<lparr>inner_in := ii, inner_rest := irest, clk := c,
          pend := pend s \<union> (if sig then {(DDiode, 2)} else {})\<rparr>"
  by (cases rule: step.cases) auto

lemma diode_step_dest:
  "step s (DiodeRun c f) s' \<Longrightarrow>
   (c = 1 \<and> s' = dd_loop f (s\<lparr>pend := pend s - {(DDiode, 1)}\<rparr>)) \<or>
   (c = 2 \<and> s' = s\<lparr>pend := pend s - {(DDiode, 2)}\<rparr>)"
  by (cases rule: step.cases) auto

section \<open>Theorem 1: the diode writes nothing but flag-clears outward\<close>

text \<open>The only mutation \<open>ddiode.c\<close> ever performs on the outer-side buffer is
  setting a \<open>flags\<close> field to \<open>0\<close> (a constant).  In particular no payload byte
  and no length field of externally readable memory is ever written by the
  diode -- there is no way for it to copy inner data outward.\<close>

lemma dd_loop_outer_out:
  "outer_out (dd_loop n s) k = outer_out s k \<or>
   outer_out (dd_loop n s) k = (outer_out s k)\<lparr>slot_flags := 0\<rparr>"
proof (induction n arbitrary: s)
  case 0 then show ?case by simp
next
  case (Suc n)
  consider (stop) "slot_flags (outer_out s (dd_oo_idx s)) = 0"
    | (skip) "slot_flags (outer_out s (dd_oo_idx s)) \<noteq> 0"
             "slot_flags (inner_in s (dd_ii_idx s)) = 1"
    | (copy) "slot_flags (outer_out s (dd_oo_idx s)) \<noteq> 0"
             "slot_flags (inner_in s (dd_ii_idx s)) \<noteq> 1"
    by blast
  then show ?case
  proof cases
    case stop then show ?thesis by simp
  next
    case skip then show ?thesis by simp
  next
    case copy
    let ?s3 = "consume_src (dd_oo_idx s)
                 (write_dst (outer_out s (dd_oo_idx s))
                   (s\<lparr>dd_oo_idx := Suc (dd_oo_idx s) mod BUFFER_MAX\<rparr>))"
    have unf: "dd_loop (Suc n) s = dd_loop n ?s3" using copy by simp
    have s3k: "outer_out ?s3 k = outer_out s k \<or>
               outer_out ?s3 k = (outer_out s k)\<lparr>slot_flags := 0\<rparr>"
      by (auto simp: consume_src_def write_dst_def)
    from Suc.IH[of ?s3] s3k show ?thesis
      unfolding unf by auto
  qed
qed

theorem diode_outer_writes_only_flag_clears:
  assumes "step s (DiodeRun c f) s'"
  shows "outer_out s' k = outer_out s k \<or>
         outer_out s' k = (outer_out s k)\<lparr>slot_flags := 0\<rparr>"
proof -
  from diode_step_dest[OF assms] show ?thesis
  proof (elim disjE conjE)
    assume "s' = dd_loop f (s\<lparr>pend := pend s - {(DDiode, 1)}\<rparr>)"
    then show ?thesis
      using dd_loop_outer_out[of f "s\<lparr>pend := pend s - {(DDiode, 1)}\<rparr>" k] by simp
  next
    assume "s' = s\<lparr>pend := pend s - {(DDiode, 2)}\<rparr>"
    then show ?thesis by simp
  qed
qed

corollary diode_preserves_outer_payload:
  assumes "step s (DiodeRun c f) s'"
  shows "slot_len (outer_out s' k) = slot_len (outer_out s k)"
    and "slot_data (outer_out s' k) = slot_data (outer_out s k)"
  using diode_outer_writes_only_flag_clears[OF assms, of k] by auto

section \<open>Theorem 2: provenance of externally readable payloads\<close>

text \<open>Lifting Theorem 1 over whole runs: every payload (length + data bytes)
  in the externally readable channel buffer \<open>eth_outer_output\<close> is either the
  zero-initialised content or one that an outer-side step itself wrote there.
  Inner-side data never appears in outer-side memory, regardless of how the
  (untrusted) drivers behave.\<close>

definition payload :: "slot \<Rightarrow> nat \<times> (nat \<Rightarrow> nat)" where
  "payload sl = (slot_len sl, slot_data sl)"

lemma step_outer_payload:
  assumes "step s l s'"
  shows "payload (outer_out s' k) = payload (outer_out s k) \<or>
         (\<exists>oo orest c b. l = OuterAct oo orest c b \<and> outer_out s' = oo)"
  using assms
proof (cases rule: step.cases)
  case (diode_run1 f)
  then show ?thesis
    using dd_loop_outer_out[of f "s\<lparr>pend := pend s - {(DDiode, 1)}\<rparr>" k]
    by (auto simp: payload_def)
qed (auto simp: payload_def)

theorem outer_payload_provenance:
  assumes "run s ls s'"
  shows "payload (outer_out s' k) = payload (outer_out s k) \<or>
         (\<exists>oo orest c b. OuterAct oo orest c b \<in> set ls \<and>
                         payload (outer_out s' k) = payload (oo k))"
  using assms
proof (induction rule: run.induct)
  case (run_nil s) then show ?case by simp
next
  case (run_step s l s1 ls s2)
  from run_step.IH show ?case
  proof (elim disjE)
    assume A: "payload (outer_out s2 k) = payload (outer_out s1 k)"
    from step_outer_payload[OF run_step.hyps(1), of k] show ?case
    proof (elim disjE)
      assume "payload (outer_out s1 k) = payload (outer_out s k)"
      with A show ?case by simp
    next
      assume "\<exists>oo orest c b. l = OuterAct oo orest c b \<and> outer_out s1 = oo"
      then obtain oo orest c b where l: "l = OuterAct oo orest c b"
        and oo: "outer_out s1 = oo" by blast
      have "payload (outer_out s2 k) = payload (oo k)" using A oo by simp
      with l show ?case by auto
    qed
  next
    assume "\<exists>oo orest c b. OuterAct oo orest c b \<in> set ls \<and>
                           payload (outer_out s2 k) = payload (oo k)"
    then show ?case by auto
  qed
qed

corollary outer_memory_confidentiality:
  assumes "run init_state ls s"
  shows "payload (outer_out s k) = payload zero_slot \<or>
         (\<exists>oo orest c b. OuterAct oo orest c b \<in> set ls \<and>
                         payload (outer_out s k) = payload (oo k))"
  using outer_payload_provenance[OF assms] by (auto simp: init_state_def)

section \<open>Theorem 3: what the diode forwards inward is verbatim outer traffic\<close>

text \<open>Integrity of the forwarding path: whenever a \<open>ddiode\<close> activation changes
  a slot of \<open>eth_inner_input\<close>, the new slot carries the length and (first
  \<open>data_length\<close> bytes of the) payload of an occupied \<open>eth_outer_output\<close> slot
  as it stood at the start of the activation, with \<open>flags = 1\<close>.  The diode
  invents no data and modifies none in transit.  (Residual bytes of the
  destination slot beyond \<open>data_length\<close> are whatever was there before --
  faithful to \<open>mycpy\<close> -- and a consumer must, as \<open>eth.c\<close> does, only use
  \<open>data_length\<close> bytes.)\<close>

lemma dd_loop_forward_verbatim:
  assumes "inner_in (dd_loop n s) k \<noteq> inner_in s k"
  shows "slot_flags (inner_in (dd_loop n s) k) = 1 \<and>
         (\<exists>j. slot_flags (outer_out s j) \<noteq> 0 \<and>
              slot_len (inner_in (dd_loop n s) k) = slot_len (outer_out s j) \<and>
              (\<forall>i < slot_len (outer_out s j).
                 slot_data (inner_in (dd_loop n s) k) i = slot_data (outer_out s j) i))"
  using assms
proof (induction n arbitrary: s)
  case 0 then show ?case by simp
next
  case (Suc n)
  consider (stop) "slot_flags (outer_out s (dd_oo_idx s)) = 0"
    | (skip) "slot_flags (outer_out s (dd_oo_idx s)) \<noteq> 0"
             "slot_flags (inner_in s (dd_ii_idx s)) = 1"
    | (copy) "slot_flags (outer_out s (dd_oo_idx s)) \<noteq> 0"
             "slot_flags (inner_in s (dd_ii_idx s)) \<noteq> 1"
    by blast
  then show ?case
  proof cases
    case stop with Suc.prems show ?thesis by simp
  next
    case skip with Suc.prems show ?thesis by simp
  next
    case copy
    define bd where "bd = outer_out s (dd_oo_idx s)"
    define s3 where "s3 = consume_src (dd_oo_idx s)
                            (write_dst bd (s\<lparr>dd_oo_idx := Suc (dd_oo_idx s) mod BUFFER_MAX\<rparr>))"
    have unf: "dd_loop (Suc n) s = dd_loop n s3"
      using copy by (simp add: bd_def s3_def)
    have inner_s3: "inner_in s3 = (inner_in s)(dd_ii_idx s :=
        \<lparr>slot_len = slot_len bd, slot_flags = 1,
         slot_data = copy_bytes (slot_len bd) (slot_data bd)
                       (slot_data (inner_in s (dd_ii_idx s)))\<rparr>)"
      by (simp add: s3_def consume_src_def write_dst_def)
    have outer_s3: "outer_out s3 =
        (outer_out s)(dd_oo_idx s := (outer_out s (dd_oo_idx s))\<lparr>slot_flags := 0\<rparr>)"
      by (simp add: s3_def consume_src_def write_dst_def)
    show ?thesis
    proof (cases "inner_in (dd_loop n s3) k = inner_in s3 k")
      case True
      with Suc.prems unf have "inner_in s3 k \<noteq> inner_in s k" by simp
      with inner_s3 have kd: "k = dd_ii_idx s" by (auto split: if_split_asm)
      have h1: "slot_flags (inner_in (dd_loop (Suc n) s) k) = 1"
        and h2: "slot_len (inner_in (dd_loop (Suc n) s) k) =
                 slot_len (outer_out s (dd_oo_idx s))"
        and h3: "\<forall>i < slot_len (outer_out s (dd_oo_idx s)).
                   slot_data (inner_in (dd_loop (Suc n) s) k) i =
                   slot_data (outer_out s (dd_oo_idx s)) i"
        using True unf inner_s3 kd by (auto simp: copy_bytes_def bd_def)
      from h1 h2 h3 copy(1) show ?thesis by blast
    next
      case False
      from Suc.IH[OF False] obtain j where
        ih1: "slot_flags (inner_in (dd_loop n s3) k) = 1" and
        j1: "slot_flags (outer_out s3 j) \<noteq> 0" and
        j2: "slot_len (inner_in (dd_loop n s3) k) = slot_len (outer_out s3 j)" and
        j3: "\<forall>i < slot_len (outer_out s3 j).
               slot_data (inner_in (dd_loop n s3) k) i = slot_data (outer_out s3 j) i"
        by blast
      have jneq: "j \<noteq> dd_oo_idx s"
        using j1 by (auto simp: outer_s3)
      then have same: "outer_out s3 j = outer_out s j" by (simp add: outer_s3)
      from ih1 j1 j2 j3 show ?thesis unfolding unf same by blast
    qed
  qed
qed

theorem diode_forwards_verbatim:
  assumes "step s (DiodeRun c f) s'" and "inner_in s' k \<noteq> inner_in s k"
  shows "slot_flags (inner_in s' k) = 1 \<and>
         (\<exists>j. slot_flags (outer_out s j) \<noteq> 0 \<and>
              slot_len (inner_in s' k) = slot_len (outer_out s j) \<and>
              (\<forall>i < slot_len (outer_out s j).
                 slot_data (inner_in s' k) i = slot_data (outer_out s j) i))"
proof -
  from diode_step_dest[OF assms(1)] show ?thesis
  proof (elim disjE conjE)
    assume s': "s' = dd_loop f (s\<lparr>pend := pend s - {(DDiode, 1)}\<rparr>)"
    let ?s0 = "s\<lparr>pend := pend s - {(DDiode, 1)}\<rparr>"
    have ne: "inner_in (dd_loop f ?s0) k \<noteq> inner_in ?s0 k"
      using assms(2) s' by simp
    from dd_loop_forward_verbatim[OF ne] show ?thesis
      using s' by simp
  next
    assume "s' = s\<lparr>pend := pend s - {(DDiode, 2)}\<rparr>"
    with assms(2) show ?thesis by simp
  qed
qed

section \<open>Theorem 4: signal flow\<close>

text \<open>\<open>ddiode.c\<close> contains a single \<open>microkit_notify\<close>, to \<open>INNER_INPUT_CH\<close>:
  a diode activation can signal the inner driver, never the outer one.
  Together with the SDF channel layout (\<open>no_outer_inner_channel\<close>), no
  notification path leads from the inner side back to the outer side: the
  inner driver can only signal \<open>ddiode\<close> channel 2, whose handler is the no-op
  below.\<close>

lemma dd_loop_pend: "pend (dd_loop n s) \<subseteq> pend s \<union> {(EthInner, 2)}"
proof (induction n arbitrary: s)
  case 0 then show ?case by auto
next
  case (Suc n)
  consider (stop) "slot_flags (outer_out s (dd_oo_idx s)) = 0"
    | (skip) "slot_flags (outer_out s (dd_oo_idx s)) \<noteq> 0"
             "slot_flags (inner_in s (dd_ii_idx s)) = 1"
    | (copy) "slot_flags (outer_out s (dd_oo_idx s)) \<noteq> 0"
             "slot_flags (inner_in s (dd_ii_idx s)) \<noteq> 1"
    by blast
  then show ?case
  proof cases
    case stop then show ?thesis by auto
  next
    case skip then show ?thesis by auto
  next
    case copy
    let ?s3 = "consume_src (dd_oo_idx s)
                 (write_dst (outer_out s (dd_oo_idx s))
                   (s\<lparr>dd_oo_idx := Suc (dd_oo_idx s) mod BUFFER_MAX\<rparr>))"
    have unf: "dd_loop (Suc n) s = dd_loop n ?s3" using copy by simp
    have p3: "pend ?s3 = insert (EthInner, 2) (pend s)"
      by (simp add: consume_src_def write_dst_def)
    show ?thesis using Suc.IH[of ?s3] unfolding unf p3 by blast
  qed
qed

theorem diode_signals_inner_only:
  assumes "step s (DiodeRun c f) s'"
  shows "pend s' \<subseteq> pend s \<union> {(EthInner, 2)}"
  using diode_step_dest[OF assms]
        dd_loop_pend[of f "s\<lparr>pend := pend s - {(DDiode, 1)}\<rparr>"]
  by auto

text \<open>The inner-to-diode notification is consumed with no memory effect --
  exactly the commented-out \<open>INNER_INPUT_CH\<close> branch of \<open>ddiode.c\<close>.\<close>

theorem inner_notification_noop:
  assumes "step s (DiodeRun 2 f) s'"
  shows "s' = s\<lparr>pend := pend s - {(DDiode, 2)}\<rparr>"
  using diode_step_dest[OF assms] by auto

section \<open>Theorem 5: noninterference modulo occupancy\<close>

text \<open>The positive flow theorem.  Relate two system states that agree on
  everything the outer side and the diode can observe -- the outer buffer, the
  diode's indices and the pending signals -- and on the OCCUPANCY (the flags)
  of the inner buffer, while the inner payloads, the inner-private regions and
  the clock page are arbitrary.  Then matching steps preserve the relation:
  in particular the entire evolution of the outer-side buffer is independent
  of every inner payload byte.  What the relation does NOT include -- inner
  flags occupancy and the clock page -- is exactly what can leak (Finding 1
  and Finding 2): the hypotheses of this theorem are tight, as the
  counterexample in the next section shows.\<close>

definition R :: "state \<Rightarrow> state \<Rightarrow> bool" where
  "R s t \<equiv>
     outer_out s = outer_out t \<and>
     dd_oo_idx s = dd_oo_idx t \<and> dd_ii_idx s = dd_ii_idx t \<and>
     pend s = pend t \<and>
     (\<forall>k. slot_flags (inner_in s k) = slot_flags (inner_in t k))"

fun lmatch :: "label \<Rightarrow> label \<Rightarrow> bool" where
  "lmatch (OuterAct oo orest c b) (OuterAct oo' orest' c' b') =
     (oo = oo' \<and> b = b')"
| "lmatch (InnerAct ii irest c b) (InnerAct ii' irest' c' b') =
     ((\<forall>k. slot_flags (ii k) = slot_flags (ii' k)) \<and> b = b')"
| "lmatch (DiodeRun ch f) (DiodeRun ch' f') = (ch = ch' \<and> f = f')"
| "lmatch _ _ = False"

lemma R_write_dst: "R s t \<Longrightarrow> R (write_dst bd s) (write_dst bd t)"
  by (auto simp: R_def write_dst_def)

lemma R_consume_src: "R s t \<Longrightarrow> R (consume_src j s) (consume_src j t)"
  by (simp add: R_def consume_src_def)

lemma R_bump: "R s t \<Longrightarrow> R (s\<lparr>dd_oo_idx := i\<rparr>) (t\<lparr>dd_oo_idx := i\<rparr>)"
  by (simp add: R_def)

lemma dd_loop_R:
  assumes "R s t"
  shows "R (dd_loop n s) (dd_loop n t)"
  using assms
proof (induction n arbitrary: s t)
  case 0 then show ?case by simp
next
  case (Suc n)
  have oo: "outer_out s = outer_out t" and oi: "dd_oo_idx s = dd_oo_idx t"
    and ii: "dd_ii_idx s = dd_ii_idx t"
    and fl: "\<And>k. slot_flags (inner_in s k) = slot_flags (inner_in t k)"
    using Suc.prems by (auto simp: R_def)
  consider (stop) "slot_flags (outer_out s (dd_oo_idx s)) = 0"
    | (skip) "slot_flags (outer_out s (dd_oo_idx s)) \<noteq> 0"
             "slot_flags (inner_in s (dd_ii_idx s)) = 1"
    | (copy) "slot_flags (outer_out s (dd_oo_idx s)) \<noteq> 0"
             "slot_flags (inner_in s (dd_ii_idx s)) \<noteq> 1"
    by blast
  then show ?case
  proof cases
    case stop
    then have "dd_loop (Suc n) s = s" "dd_loop (Suc n) t = t"
      using oo oi by simp_all
    with Suc.prems show ?thesis by simp
  next
    case skip
    then have "dd_loop (Suc n) s = s\<lparr>dd_oo_idx := Suc (dd_oo_idx s) mod BUFFER_MAX\<rparr>"
      and "dd_loop (Suc n) t = t\<lparr>dd_oo_idx := Suc (dd_oo_idx t) mod BUFFER_MAX\<rparr>"
      using oo oi ii fl by simp_all
    with Suc.prems oi show ?thesis by (auto intro: R_bump)
  next
    case copy
    have ct1: "slot_flags (outer_out t (dd_oo_idx t)) \<noteq> 0"
      using copy(1) oo oi by simp
    have ct2: "slot_flags (inner_in t (dd_ii_idx t)) \<noteq> 1"
      using copy(2) fl ii by simp
    have us: "dd_loop (Suc n) s = dd_loop n
        (consume_src (dd_oo_idx s)
          (write_dst (outer_out s (dd_oo_idx s))
            (s\<lparr>dd_oo_idx := Suc (dd_oo_idx s) mod BUFFER_MAX\<rparr>)))"
      using copy by simp
    have ut: "dd_loop (Suc n) t = dd_loop n
        (consume_src (dd_oo_idx s)
          (write_dst (outer_out s (dd_oo_idx s))
            (t\<lparr>dd_oo_idx := Suc (dd_oo_idx s) mod BUFFER_MAX\<rparr>)))"
      using ct1 ct2 by (simp add: oo oi)
    have "R (s\<lparr>dd_oo_idx := Suc (dd_oo_idx s) mod BUFFER_MAX\<rparr>)
            (t\<lparr>dd_oo_idx := Suc (dd_oo_idx s) mod BUFFER_MAX\<rparr>)"
      using Suc.prems by (rule R_bump)
    then have "R (consume_src (dd_oo_idx s)
                   (write_dst (outer_out s (dd_oo_idx s))
                     (s\<lparr>dd_oo_idx := Suc (dd_oo_idx s) mod BUFFER_MAX\<rparr>)))
                 (consume_src (dd_oo_idx s)
                   (write_dst (outer_out s (dd_oo_idx s))
                     (t\<lparr>dd_oo_idx := Suc (dd_oo_idx s) mod BUFFER_MAX\<rparr>)))"
      by (intro R_consume_src R_write_dst)
    then have "R (dd_loop n (consume_src (dd_oo_idx s)
                    (write_dst (outer_out s (dd_oo_idx s))
                      (s\<lparr>dd_oo_idx := Suc (dd_oo_idx s) mod BUFFER_MAX\<rparr>))))
                 (dd_loop n (consume_src (dd_oo_idx s)
                    (write_dst (outer_out s (dd_oo_idx s))
                      (t\<lparr>dd_oo_idx := Suc (dd_oo_idx s) mod BUFFER_MAX\<rparr>))))"
      by (rule Suc.IH)
    with us ut show ?thesis by simp
  qed
qed

lemma step_R:
  assumes st1: "step s l s'" and st2: "step t m t'"
    and lm: "lmatch l m" and R: "R s t"
  shows "R s' t'"
  using st1
proof (cases rule: step.cases)
  case (outer_act oo orest c sig)
  obtain orest' c' where m: "m = OuterAct oo orest' c' sig"
    using lm unfolding outer_act(1) by (cases m) auto
  have t': "t' = t\<lparr>outer_out := oo, outer_rest := orest', clk := c',
                   pend := pend t \<union> (if sig then {(DDiode, 1)} else {})\<rparr>"
    by (rule step_outer_dest[OF st2[unfolded m]])
  show ?thesis using R unfolding outer_act(2) t' by (auto simp: R_def)
next
  case (inner_act ii irest c sig)
  obtain ii' irest' c' where m: "m = InnerAct ii' irest' c' sig"
    and fl: "\<forall>k. slot_flags (ii k) = slot_flags (ii' k)"
    using lm unfolding inner_act(1) by (cases m) auto
  have t': "t' = t\<lparr>inner_in := ii', inner_rest := irest', clk := c',
                   pend := pend t \<union> (if sig then {(DDiode, 2)} else {})\<rparr>"
    by (rule step_inner_dest[OF st2[unfolded m]])
  show ?thesis using R fl unfolding inner_act(2) t' by (auto simp: R_def)
next
  case (diode_run1 f)
  have m: "m = DiodeRun 1 f" using lm unfolding diode_run1(1) by (cases m) auto
  have t': "t' = dd_loop f (t\<lparr>pend := pend t - {(DDiode, 1)}\<rparr>)"
    using diode_step_dest[OF st2[unfolded m]] by auto
  have "R (s\<lparr>pend := pend s - {(DDiode, 1)}\<rparr>) (t\<lparr>pend := pend t - {(DDiode, 1)}\<rparr>)"
    using R by (auto simp: R_def)
  from dd_loop_R[OF this] show ?thesis unfolding diode_run1(2) t' .
next
  case (diode_run2 f)
  have m: "m = DiodeRun 2 f" using lm unfolding diode_run2(1) by (cases m) auto
  have t': "t' = t\<lparr>pend := pend t - {(DDiode, 2)}\<rparr>"
    using diode_step_dest[OF st2[unfolded m]] by auto
  show ?thesis using R unfolding diode_run2(2) t' by (auto simp: R_def)
qed

theorem noninterference_modulo_occupancy:
  assumes "run s ls s'" and "run t ms t'"
    and "list_all2 lmatch ls ms" and "R s t"
  shows "R s' t'"
  using assms
proof (induction arbitrary: t ms rule: run.induct)
  case (run_nil s)
  then have "ms = []" by (auto dest: list_all2_lengthD)
  with run_nil show ?case by auto
next
  case (run_step s l s1 ls s2)
  from run_step.prems obtain m ms' where ms: "ms = m # ms'"
    and lm: "lmatch l m" and rest: "list_all2 lmatch ls ms'"
    by (auto simp: list_all2_Cons1)
  from run_step.prems(1)[unfolded ms] obtain t1 where
    t1: "step t m t1" "run t1 ms' t'" by auto
  have "R s1 t1" by (rule step_R[OF run_step.hyps(1) t1(1) lm run_step.prems(3)])
  from run_step.IH[OF t1(2) rest this] show ?case .
qed

corollary outer_independent_of_inner_payloads:
  assumes "run init_state ls s" and "run init_state ms t"
    and "list_all2 lmatch ls ms"
  shows "outer_out s = outer_out t"
proof -
  have "R init_state init_state" by (simp add: R_def)
  from noninterference_modulo_occupancy[OF assms(1,2,3) this]
  show ?thesis by (simp add: R_def)
qed

section \<open>Theorem 6 (FINDING 2): the occupancy hypothesis is necessary --
  a backpressure channel from inner to outer\<close>

text \<open>Strict noninterference FAILS for the implementation: the inner side can
  influence externally readable memory.  The mechanism is \<open>ddiode.c\<close>'s
  conditional consume: \<open>bd->flags = 0\<close> is executed only if the destination
  slot in \<open>eth_inner_input\<close> was free.  \<open>eth_inner\<close> controls that buffer (it
  maps it rw and clears flags as it drains), so the inner side controls
  whether the diode clears the source flag in \<open>eth_outer_output\<close> -- a value
  \<open>eth_outer\<close> reads (it is its drop-or-send decision).  Below: two runs whose
  outer-side and diode labels are identical (they differ only in inner-side
  activity) end with observably different outer buffers.  Bandwidth is one
  bit per skipped slot; it is a storage channel, present regardless of
  scheduling.

  The same witness run exhibits FINDING 3, a functional defect: after the
  skip, \<open>outer_output_index\<close> has moved past slot 0 while slot 0 is still
  flagged.  The skipped packet is not dropped and not delivered: it sits
  until the index wraps around (1023 slots later), is then delivered stale
  and out of order; in the interim \<open>eth_outer\<close>, whose producer index will
  find the slot occupied, drops traffic ("dropping packet, no space in
  channel buffer", eth.c) without advancing.  Remediation for both findings:
  clear \<open>bd->flags\<close> (drop the packet) in the destination-full branch -- a
  diode should prefer loss to backpressure -- after which Theorem 5 holds
  with no occupancy hypothesis on \<open>InnerAct\<close> labels.\<close>

definition pkt1 :: slot where
  "pkt1 = \<lparr>slot_len = 1, slot_flags = 1, slot_data = (\<lambda>_. 7)\<rparr>"

definition oo1 :: "nat \<Rightarrow> slot" where
  "oo1 = (\<lambda>_. zero_slot)(0 := pkt1)"

definition iiA :: "nat \<Rightarrow> slot" where
  "iiA = (\<lambda>_. zero_slot)(0 := zero_slot\<lparr>slot_flags := 1\<rparr>)"
  \<comment> \<open>run A: the inner side has left slot 0 of eth_inner_input occupied\<close>

definition iiB :: "nat \<Rightarrow> slot" where
  "iiB = (\<lambda>_. zero_slot)"
  \<comment> \<open>run B: the inner side has drained eth_inner_input\<close>

fun outer_visible :: "label \<Rightarrow> bool" where
  "outer_visible (InnerAct ii irest c b) = False"
| "outer_visible _ = True"

theorem finding2_backpressure_channel:
  "\<exists>lsa lsb sa sb.
     run init_state lsa sa \<and> run init_state lsb sb \<and>
     filter outer_visible lsa = filter outer_visible lsb \<and>
     slot_flags (outer_out sa 0) = 1 \<and> slot_flags (outer_out sb 0) = 0 \<and>
     dd_oo_idx sa = 1"
proof -
  \<comment> \<open>common first step: the outer side produces a packet into slot 0 of
     eth_outer_output and signals the diode\<close>
  let ?l1 = "OuterAct oo1 0 0 True"
  let ?s1 = "init_state\<lparr>outer_out := oo1, outer_rest := 0, clk := 0,
                pend := pend init_state \<union> (if True then {(DDiode, 1)} else {})\<rparr>"
  have e1: "step init_state ?l1 ?s1" by (rule step.outer_act)
  let ?l3 = "DiodeRun 1 (Suc 0)"

  \<comment> \<open>run A: inner side leaves the destination slot occupied\<close>
  let ?l2a = "InnerAct iiA 0 0 False"
  let ?s2a = "?s1\<lparr>inner_in := iiA, inner_rest := 0, clk := 0,
                  pend := pend ?s1 \<union> (if False then {(DDiode, 2)} else {})\<rparr>"
  have e2a: "step ?s1 ?l2a ?s2a" by (rule step.inner_act)
  let ?s2a' = "?s2a\<lparr>pend := pend ?s2a - {(DDiode, 1)}\<rparr>"
  have e3a: "step ?s2a ?l3 (dd_loop (Suc 0) ?s2a')"
    by (rule step.diode_run1) (simp add: init_state_def)
  have ra: "run init_state [?l1, ?l2a, ?l3] (dd_loop (Suc 0) ?s2a')"
    by (rule run.run_step[OF e1 run.run_step[OF e2a
              run.run_step[OF e3a run.run_nil]]])
  have fa: "slot_flags (outer_out (dd_loop (Suc 0) ?s2a') 0) = 1"
    by (simp add: init_state_def oo1_def pkt1_def iiA_def zero_slot_def
                  BUFFER_MAX_def)
  have ia: "dd_oo_idx (dd_loop (Suc 0) ?s2a') = 1"
    by (simp add: init_state_def oo1_def pkt1_def iiA_def zero_slot_def
                  BUFFER_MAX_def)

  \<comment> \<open>run B: inner side has drained its buffer\<close>
  let ?l2b = "InnerAct iiB 0 0 False"
  let ?s2b = "?s1\<lparr>inner_in := iiB, inner_rest := 0, clk := 0,
                  pend := pend ?s1 \<union> (if False then {(DDiode, 2)} else {})\<rparr>"
  have e2b: "step ?s1 ?l2b ?s2b" by (rule step.inner_act)
  let ?s2b' = "?s2b\<lparr>pend := pend ?s2b - {(DDiode, 1)}\<rparr>"
  have e3b: "step ?s2b ?l3 (dd_loop (Suc 0) ?s2b')"
    by (rule step.diode_run1) (simp add: init_state_def)
  have rb: "run init_state [?l1, ?l2b, ?l3] (dd_loop (Suc 0) ?s2b')"
    by (rule run.run_step[OF e1 run.run_step[OF e2b
              run.run_step[OF e3b run.run_nil]]])
  have fb: "slot_flags (outer_out (dd_loop (Suc 0) ?s2b') 0) = 0"
    by (simp add: init_state_def oo1_def pkt1_def iiB_def zero_slot_def
                  BUFFER_MAX_def consume_src_def write_dst_def)

  have filt: "filter outer_visible [?l1, ?l2a, ?l3] =
              filter outer_visible [?l1, ?l2b, ?l3]"
    by simp
  have conj:
    "run init_state [?l1, ?l2a, ?l3] (dd_loop (Suc 0) ?s2a') \<and>
     run init_state [?l1, ?l2b, ?l3] (dd_loop (Suc 0) ?s2b') \<and>
     filter outer_visible [?l1, ?l2a, ?l3] =
       filter outer_visible [?l1, ?l2b, ?l3] \<and>
     slot_flags (outer_out (dd_loop (Suc 0) ?s2a') 0) = 1 \<and>
     slot_flags (outer_out (dd_loop (Suc 0) ?s2b') 0) = 0 \<and>
     dd_oo_idx (dd_loop (Suc 0) ?s2a') = 1"
    using ra rb filt fa fb ia by (intro conjI)
  show ?thesis by (intro exI) (rule conj)
qed

section \<open>Summary of the verification\<close>

text \<open>
  Verified guarantees (with the drivers UNTRUSTED):

  \<^item> Theorem 1/2 (\<open>outer_memory_confidentiality\<close>): the diode never writes
    anything but the constant flag-clear into externally readable memory;
    every payload in \<open>eth_outer_output\<close> originates on the outer side.  No
    inner payload byte can ever appear in outer-side memory.
  \<^item> Theorem 3 (\<open>diode_forwards_verbatim\<close>): the diode forwards outer packets
    inward verbatim and invents nothing.
  \<^item> Theorem 4 (\<open>diode_signals_inner_only\<close>, \<open>inner_notification_noop\<close>): the
    only notification the diode emits goes inward; the inward notification it
    receives has no effect (the commented-out branch of \<open>ddiode.c\<close>).
  \<^item> Theorem 5 (\<open>outer_independent_of_inner_payloads\<close>): the entire evolution
    of outer-side buffer memory is independent of inner payload contents.

  Findings (each machine-checked above):

  \<^item> FINDING 1 (\<open>finding1_clk_shared\<close>, SDF): \<open>eth_clk\<close> is mapped rw into both
    driver PDs -- a shared writable region bypassing the diode.  Isolation
    currently also rests on trusting \<open>eth.c\<close>'s use of the clock registers.
    Recommend separate clock pages or a dedicated clock-driver PD.
  \<^item> FINDING 2 (\<open>finding2_backpressure_channel\<close>, ddiode.c): a 1-bit-per-slot
    storage channel from the inner side to the outer side via the conditional
    source-flag clear.  Strict noninterference fails; Theorem 5's occupancy
    hypothesis is exactly the residual channel.
  \<^item> FINDING 3 (same witness, ddiode.c): on destination-full the source slot
    is skipped but left flagged while the read index advances past it --
    stale, out-of-order delivery after index wrap-around, and a producer drop
    window in \<open>eth_outer\<close> meanwhile.

  Remediation for Findings 2 and 3: in the destination-full branch, clear
  \<open>bd->flags\<close> and continue (drop the packet).  A diode should prefer loss to
  backpressure; with that change Theorem 5 holds without any hypothesis on
  inner-side labels (full noninterference for buffer memory), and no slot is
  ever skipped-but-flagged.
\<close>

end
