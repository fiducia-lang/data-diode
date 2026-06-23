theory EthForward
  imports DataDiodeImpl
begin

section \<open>Overview: end-to-end forwarding correctness\<close>

text \<open>
  This theory complements the confidentiality development of \<open>DataDiodeImpl\<close>
  with a \<^emph>\<open>functional-correctness\<close> property of the whole pipeline, and in
  doing so it finally brings \<open>eth.c\<close> -- the driver code that \<open>DataDiodeImpl\<close>
  deliberately treated as an untrusted black box -- inside the model.

  Target property (informal).  A \<^emph>\<open>forwardable\<close> frame that arrives at the
  public NIC of \<open>eth_outer\<close> is delivered to the private NIC of \<open>eth_inner\<close>
  with its payload unchanged (modulo the 4-byte frame-check sequence that the
  receiving NIC strips).  Formally: the bytes the inner NIC transmits are a
  verbatim prefix of the bytes the outer NIC received.

  The data path, read off \<open>eth.c\<close> and \<open>datadiode.system\<close>:

  \<^enum> \<open>eth_outer.handle_rx\<close> (NIC IRQ): a frame in the receive ring
    (\<open>rbd\<close> / \<open>packet_buffer\<close>) that is not addressed to \<open>eth_outer\<close> itself
    (\<open>pass_through\<close>) is copied into the channel buffer \<open>eth_outer_output\<close> with
    \<open>data_length := rbd[i].data_length - 4\<close> (FCS strip), flagged ready, and the
    diode is notified.
  \<^enum> \<open>ddiode\<close> (\<open>OUTER_OUTPUT_CH\<close>): drains \<open>eth_outer_output\<close> into
    \<open>eth_inner_input\<close> \<^emph>\<open>verbatim\<close> -- already proved as
    \<open>diode_forwards_verbatim\<close> in \<open>DataDiodeImpl\<close>; reused here unchanged.
  \<^enum> \<open>eth_inner\<close> (\<open>INPUT_CH\<close>): drains \<open>eth_inner_input\<close>, calling \<open>send_frame\<close>
    on each ready slot, which copies the payload \<^emph>\<open>verbatim\<close> into the transmit
    ring (\<open>tbd\<close> / \<open>packet_buffer\<close>) and kicks the DMA engine.

  Structure of the proof.  The three protection domains are kept as three
  separate models, for readability and as a \<^emph>\<open>fair\<close> baseline (a hand-written,
  hand-composed development is exactly the cost that the CoreFi / Duet pipeline
  is meant to remove).  Proof effort is nonetheless \<^emph>\<open>shared\<close>:

  \<^item> \<open>eth_outer.handle_rx\<close> and \<open>eth_inner\<close>'s \<open>INPUT_CH\<close> handler are two
    \<^emph>\<open>interpretations\<close> of a single locale \<open>ring_forwarder\<close>, which
    models the common shape of both handlers (walk a source ring; for each
    ready source slot whose destination is free, copy the payload and advance;
    on a full destination, drop) and proves the forwarding lemma
    \<open>gloop_forwards\<close> \<^emph>\<open>once\<close>;
  \<^item> the diode is reused wholesale from \<open>DataDiodeImpl\<close>;
  \<^item> the per-hop guarantees are combined by a small relational-algebra lemma
    (\<open>delivers_trans\<close>) into the end-to-end theorem.

  Modelling assumptions are those of \<open>DataDiodeImpl\<close> (sequential consistency,
  atomic handler activations, a free iteration bound modelling preemption),
  plus: the NIC is modelled as the producer of receive-ring contents and the
  consumer of transmit-ring contents (a DMA agent treated, here, as a trusted
  oracle -- contrast \<open>DataDiodeDMA\<close>, where it is adversarial).  The NIC flag
  conventions of \<open>eth.c\<close> (receive: bit 15 clear = filled by DMA; transmit:
  bit 15 set = owned by HW) are abstracted to single ownership markers
  \<open>RX_EMPTY\<close> / \<open>TX_BUSY\<close>; the wrap bit (bit 13) does not affect the
  payload and is elided.
\<close>

section \<open>The forwarding relation\<close>

text \<open>\<open>delivers a b n\<close>: slot \<open>b\<close> is \<open>n\<close> bytes long and its \<open>n\<close> payload bytes
  are exactly the first \<open>n\<close> payload bytes of slot \<open>a\<close>.  This is the per-hop
  contract; \<open>n\<close> is the number of bytes that survive the hop (the whole length
  for a verbatim copy, length\<open>-4\<close> for the FCS-stripping outer hop).\<close>

definition delivers :: "slot \<Rightarrow> slot \<Rightarrow> nat \<Rightarrow> bool" where
  "delivers a b n \<longleftrightarrow>
     slot_len b = n \<and> (\<forall>i<n. slot_data b i = slot_data a i)"

text \<open>Composition: a hop that carries \<open>n\<close> bytes of \<open>a\<close> into \<open>b\<close>, followed by a
  verbatim hop that carries all of \<open>b\<close> into \<open>c\<close>, carries \<open>n\<close> bytes of \<open>a\<close>
  into \<open>c\<close>.  (The second hop's width is \<^term>\<open>slot_len b\<close>, which equals \<open>n\<close>.)\<close>

lemma delivers_trans:
  assumes "delivers a b n" and "delivers b c (slot_len b)"
  shows "delivers a c n"
proof -
  from assms(1) have lb: "slot_len b = n"
    and ab: "\<forall>i<n. slot_data b i = slot_data a i" by (auto simp: delivers_def)
  from assms(2) lb have lc: "slot_len c = n"
    and bc: "\<forall>i<n. slot_data c i = slot_data b i" by (auto simp: delivers_def)
  from ab bc have "\<forall>i<n. slot_data c i = slot_data a i" by simp
  with lc show ?thesis by (simp add: delivers_def)
qed

section \<open>The shared driver model: a ring forwarder\<close>

text \<open>The state common to both \<open>eth.c\<close> handlers on their forwarding path: a
  source ring of slots with a read index, and a destination ring with a write
  index.  For \<open>eth_outer.handle_rx\<close> the source is the receive ring and the
  destination is the channel buffer \<open>eth_outer_output\<close>; for \<open>eth_inner\<close>'s
  \<open>INPUT_CH\<close> handler the source is the channel buffer \<open>eth_inner_input\<close> and the
  destination is the transmit ring.\<close>

record gstate =
  gsrc :: "nat \<Rightarrow> slot"   \<comment> \<open>source ring (receive ring / input channel buffer)\<close>
  gsi  :: nat             \<comment> \<open>source index (rbd_index / input_index)\<close>
  gdst :: "nat \<Rightarrow> slot"   \<comment> \<open>destination ring (output channel buffer / transmit ring)\<close>
  gdi  :: nat             \<comment> \<open>destination index (output_index / tbd_index)\<close>

text \<open>NIC ownership markers (see the overview): abstractions of the bit-15
  conventions in \<open>eth.c\<close>.\<close>

definition RX_EMPTY :: nat where "RX_EMPTY = 0x8000"
definition TX_BUSY  :: nat where "TX_BUSY  = 0x8000"

text \<open>Ring sizes (\<open>include/ethtype.h\<close>); the channel size \<^const>\<open>BUFFER_MAX\<close>
  comes from \<open>DataDiodeImpl\<close> (\<open>include/util.h\<close>).\<close>

definition RBD_COUNT :: nat where "RBD_COUNT = 128"
definition TBD_COUNT :: nat where "TBD_COUNT = 128"

locale ring_forwarder =
  fixes ready   :: "slot \<Rightarrow> bool"          \<comment> \<open>source slot carries a packet\<close>
    and full    :: "slot \<Rightarrow> bool"          \<comment> \<open>destination slot cannot accept one\<close>
    and lenmap  :: "nat \<Rightarrow> nat"            \<comment> \<open>payload length after the hop\<close>
    and produce :: "slot \<Rightarrow> slot \<Rightarrow> slot"  \<comment> \<open>build the destination slot (src, old dst)\<close>
    and consume :: "slot \<Rightarrow> slot"          \<comment> \<open>mark a source slot consumed\<close>
    and sbound  :: nat                      \<comment> \<open>source ring size\<close>
    and dbound  :: nat                      \<comment> \<open>destination ring size\<close>
  assumes prod_len:  "slot_len (produce s d) = lenmap (slot_len s)"
    and prod_data:   "i < lenmap (slot_len s) \<Longrightarrow> slot_data (produce s d) i = slot_data s i"
    and consume_unready: "\<not> ready (consume x)"
begin

text \<open>One loop iteration without forwarding (mark source consumed, advance the
  read index) -- the part that always happens.\<close>

definition step1 :: "gstate \<Rightarrow> gstate" where
  "step1 s = s\<lparr>gsrc := (gsrc s)(gsi s := consume (gsrc s (gsi s))),
               gsi  := Suc (gsi s) mod sbound\<rparr>"

text \<open>One iteration with forwarding: additionally copy the payload into the
  destination slot and advance the write index.\<close>

definition stepC :: "gstate \<Rightarrow> gstate" where
  "stepC s = (step1 s)\<lparr>gdst := (gdst s)(gdi s := produce (gsrc s (gsi s)) (gdst s (gdi s))),
                       gdi  := Suc (gdi s) mod dbound\<rparr>"

lemma gsrc_step1: "gsrc (step1 s) = (gsrc s)(gsi s := consume (gsrc s (gsi s)))"
  by (simp add: step1_def)
lemma gsrc_stepC: "gsrc (stepC s) = (gsrc s)(gsi s := consume (gsrc s (gsi s)))"
  by (simp add: stepC_def step1_def)
lemma gdst_step1: "gdst (step1 s) = gdst s" by (simp add: step1_def)
lemma gdst_stepC: "gdst (stepC s) = (gdst s)(gdi s := produce (gsrc s (gsi s)) (gdst s (gdi s)))"
  by (simp add: stepC_def step1_def)

text \<open>The drain loop: \<open>eth.c\<close>'s \<open>for(;;)\<close> handler, fuel-bounded.  Stop when the
  source slot is not ready; otherwise consume + advance, and forward unless the
  destination is full (in which case the frame is dropped -- the
  "no space in channel buffer" / "ran out of tx buffers" paths of \<open>eth.c\<close>).\<close>

fun gloop :: "nat \<Rightarrow> gstate \<Rightarrow> gstate" where
  "gloop 0 s = s"
| "gloop (Suc n) s =
     (if \<not> ready (gsrc s (gsi s)) then s
      else if full (gdst s (gdi s)) then gloop n (step1 s)
      else gloop n (stepC s))"

text \<open>The forwarding lemma, proved once for both drivers: every destination
  slot the loop changes ends up a \<open>lenmap\<close>-prefix copy of some source slot that
  was ready at the start of the activation.  The driver invents no payload and
  corrupts none in transit.\<close>

lemma gloop_forwards:
  assumes "gdst (gloop n s) k \<noteq> gdst s k"
  shows "\<exists>j. ready (gsrc s j) \<and>
             delivers (gsrc s j) (gdst (gloop n s) k) (lenmap (slot_len (gsrc s j)))"
  using assms
proof (induction n arbitrary: s)
  case 0 then show ?case by simp
next
  case (Suc n)
  consider (stop) "\<not> ready (gsrc s (gsi s))"
    | (drop) "ready (gsrc s (gsi s))" "full (gdst s (gdi s))"
    | (copy) "ready (gsrc s (gsi s))" "\<not> full (gdst s (gdi s))"
    by blast
  then show ?case
  proof cases
    case stop with Suc.prems show ?thesis by simp
  next
    case drop
    have unf: "gloop (Suc n) s = gloop n (step1 s)" using drop by simp
    have "gdst (gloop n (step1 s)) k \<noteq> gdst (step1 s) k"
      using Suc.prems unf by (simp add: gdst_step1)
    from Suc.IH[OF this] obtain j where
      jr: "ready (gsrc (step1 s) j)" and
      jd: "delivers (gsrc (step1 s) j) (gdst (gloop n (step1 s)) k)
                    (lenmap (slot_len (gsrc (step1 s) j)))" by blast
    have jne: "j \<noteq> gsi s"
      using jr consume_unready by (auto simp: gsrc_step1)
    then have eq: "gsrc (step1 s) j = gsrc s j" by (simp add: gsrc_step1)
    from jr jd show ?thesis unfolding unf eq by blast
  next
    case copy
    have unf: "gloop (Suc n) s = gloop n (stepC s)" using copy by simp
    show ?thesis
    proof (cases "gdst (gloop n (stepC s)) k = gdst (stepC s) k")
      case True
      \<comment> \<open>the changed slot is the one this iteration produced\<close>
      have fin: "gdst (gloop (Suc n) s) k = gdst (stepC s) k"
        using True unf by simp
      have "gdst (stepC s) k \<noteq> gdst s k" using Suc.prems fin by simp
      then have kd: "k = gdi s" by (auto simp: gdst_stepC split: if_split_asm)
      have "gdst (gloop (Suc n) s) k = produce (gsrc s (gsi s)) (gdst s (gdi s))"
        using fin kd by (simp add: gdst_stepC)
      then have "delivers (gsrc s (gsi s)) (gdst (gloop (Suc n) s) k)
                          (lenmap (slot_len (gsrc s (gsi s))))"
        by (simp add: delivers_def prod_len prod_data)
      with copy(1) show ?thesis by blast
    next
      case False
      \<comment> \<open>the changed slot is changed later in the loop; recurse\<close>
      from Suc.IH[OF False] obtain j where
        jr: "ready (gsrc (stepC s) j)" and
        jd: "delivers (gsrc (stepC s) j) (gdst (gloop n (stepC s)) k)
                      (lenmap (slot_len (gsrc (stepC s) j)))" by blast
      have jne: "j \<noteq> gsi s"
        using jr consume_unready by (auto simp: gsrc_stepC)
      then have eq: "gsrc (stepC s) j = gsrc s j" by (simp add: gsrc_stepC)
      from jr jd show ?thesis unfolding unf eq by blast
    qed
  qed
qed

end

section \<open>PD 1: eth_outer (handle_rx, pass-through forwarding)\<close>

text \<open>The outer driver's receive handler, on the forwarding path: source ring
  = the public NIC receive ring; destination = the channel buffer
  \<open>eth_outer_output\<close>.  A source slot is ready when the NIC has filled it
  (\<open>slot_flags \<noteq> RX_EMPTY\<close>, i.e. bit 15 clear); the destination is full when the
  channel slot is still occupied (\<open>flags = 1\<close>, the \<open>bd->flags == 1\<close> test);
  consuming returns the descriptor to hardware (\<open>flags := RX_EMPTY\<close>); the hop
  strips the 4-byte FCS (\<open>lenmap = \<lambda>n. n - 4\<close>).\<close>

definition produce_outer :: "slot \<Rightarrow> slot \<Rightarrow> slot" where
  "produce_outer src dst =
     \<lparr>slot_len = slot_len src - 4, slot_flags = 1,
      slot_data = copy_bytes (slot_len src - 4) (slot_data src) (slot_data dst)\<rparr>"

interpretation outer: ring_forwarder
  "\<lambda>s. slot_flags s \<noteq> RX_EMPTY"          \<comment> \<open>ready: NIC has filled the descriptor\<close>
  "\<lambda>s. slot_flags s = 1"                  \<comment> \<open>full: channel slot still occupied\<close>
  "\<lambda>n. n - 4"                            \<comment> \<open>FCS strip\<close>
  produce_outer
  "\<lambda>s. s\<lparr>slot_flags := RX_EMPTY\<rparr>"        \<comment> \<open>consume: return descriptor to HW\<close>
  RBD_COUNT BUFFER_MAX
  by unfold_locales (auto simp: produce_outer_def copy_bytes_def RX_EMPTY_def)

text \<open>Forwarding correctness of \<open>eth_outer\<close>: every channel slot the handler
  writes carries the first \<open>length-4\<close> payload bytes of a frame the NIC had
  delivered.\<close>

theorem eth_outer_forwards:
  assumes "gdst (outer.gloop n s) k \<noteq> gdst s k"
  shows "\<exists>j. slot_flags (gsrc s j) \<noteq> RX_EMPTY \<and>
             delivers (gsrc s j) (gdst (outer.gloop n s) k) (slot_len (gsrc s j) - 4)"
  using outer.gloop_forwards[OF assms] by simp

section \<open>PD 3: eth_inner (INPUT_CH handler, send_frame)\<close>

text \<open>The inner driver's channel handler: source ring = the channel buffer
  \<open>eth_inner_input\<close>; destination = the private NIC transmit ring.  A source
  slot is ready when the diode has flagged it (\<open>flags \<noteq> 0\<close>, the \<open>bd->flags == 0\<close>
  loop guard); the destination is full when the transmit descriptor is still
  owned by hardware (\<open>slot_flags = TX_BUSY\<close>, the \<open>flags & (1<<15)\<close> test in
  \<open>send_frame\<close>); consuming clears the channel flag (\<open>bd->flags := 0\<close>); the hop
  is verbatim (\<open>send_frame\<close> copies \<open>data_length\<close> bytes, \<open>lenmap = id\<close>).\<close>

definition produce_inner :: "slot \<Rightarrow> slot \<Rightarrow> slot" where
  "produce_inner src dst =
     \<lparr>slot_len = slot_len src, slot_flags = TX_BUSY,
      slot_data = copy_bytes (slot_len src) (slot_data src) (slot_data dst)\<rparr>"

interpretation inner: ring_forwarder
  "\<lambda>s. slot_flags s \<noteq> 0"                 \<comment> \<open>ready: diode has flagged the slot\<close>
  "\<lambda>s. slot_flags s = TX_BUSY"           \<comment> \<open>full: tx descriptor owned by HW\<close>
  "\<lambda>n. n"                                \<comment> \<open>verbatim\<close>
  produce_inner
  "\<lambda>s. s\<lparr>slot_flags := 0\<rparr>"               \<comment> \<open>consume: clear channel flag\<close>
  BUFFER_MAX TBD_COUNT
  by unfold_locales (auto simp: produce_inner_def copy_bytes_def TX_BUSY_def)

text \<open>Forwarding correctness of \<open>eth_inner\<close>: every transmit slot the handler
  writes carries, verbatim, the payload of a channel slot the diode had
  flagged ready.\<close>

theorem eth_inner_forwards:
  assumes "gdst (inner.gloop n s) k \<noteq> gdst s k"
  shows "\<exists>j. slot_flags (gsrc s j) \<noteq> 0 \<and>
             delivers (gsrc s j) (gdst (inner.gloop n s) k) (slot_len (gsrc s j))"
  using inner.gloop_forwards[OF assms] by simp

section \<open>PD 2: the diode, reused, restated as a hop\<close>

text \<open>The middle hop is \<open>DataDiodeImpl\<close>'s diode, with no change.  Its theorem
  \<open>diode_forwards_verbatim\<close> already says exactly that a changed
  \<open>eth_inner_input\<close> slot is a verbatim copy of an occupied \<open>eth_outer_output\<close>
  slot; we package it as a \<^const>\<open>delivers\<close> fact.\<close>

theorem diode_delivers:
  assumes "step s (DiodeRun c f) s'" and "inner_in s' k \<noteq> inner_in s k"
  shows "\<exists>j. slot_flags (outer_out s j) \<noteq> 0 \<and>
             delivers (outer_out s j) (inner_in s' k) (slot_len (outer_out s j))"
  using diode_forwards_verbatim[OF assms] by (auto simp: delivers_def)

section \<open>Composition: the end-to-end forwarding theorem\<close>

text \<open>The algebraic core: three hops compose.  Given that \<open>eth_outer\<close> carried
  \<open>n\<close> bytes of the received frame \<open>rx\<close> into the channel slot \<open>ch\<close>, that the
  diode carried \<open>ch\<close> verbatim into \<open>inn\<close>, and that \<open>eth_inner\<close> carried \<open>inn\<close>
  verbatim into the transmit slot \<open>tx\<close>, the transmit slot carries the same \<open>n\<close>
  bytes of \<open>rx\<close>.  Each hypothesis is discharged by the corresponding PD theorem
  above.\<close>

theorem end_to_end_forwarding:
  assumes outer_hop: "delivers rx ch (slot_len rx - 4)"   \<comment> \<open>eth_outer (FCS strip)\<close>
    and diode_hop:   "delivers ch inn (slot_len ch)"       \<comment> \<open>ddiode (verbatim)\<close>
    and inner_hop:   "delivers inn tx (slot_len inn)"      \<comment> \<open>eth_inner (verbatim)\<close>
  shows "delivers rx tx (slot_len rx - 4)"
proof -
  from delivers_trans[OF outer_hop diode_hop]
  have "delivers rx inn (slot_len rx - 4)" .
  from delivers_trans[OF this inner_hop] show ?thesis .
qed

text \<open>The end-to-end theorem on the actual three models, with the SDF wiring
  made explicit and one freshness side-condition per shared buffer (the
  destination ring is drained at the start of the activation -- Microkit's
  zero-initialised state, or a buffer the consumer has emptied).  Threading the
  three slot witnesses (\<open>p\<close> on the public NIC, \<open>jc\<close> in the channel, \<open>ji\<close> in the
  inner input) by hand is exactly the composition work that an extracted
  CoreFi choreography would discharge structurally.

  Reading: if \<open>eth_inner\<close> transmits anything (its transmit slot \<open>t\<close> changes),
  then there is a frame \<open>p\<close> the public NIC delivered to \<open>eth_outer\<close> whose first
  \<open>length-4\<close> payload bytes the inner NIC transmits verbatim.\<close>

theorem pipeline_forwarding:
  fixes os :: gstate and ds :: state and ist :: gstate
  assumes wire1: "outer_out ds = gdst (outer.gloop no os)"
      \<comment> \<open>eth_outer_output is the diode's source (SDF channel eth_outer.1 -- ddiode.1)\<close>
    and diode_run: "step ds (DiodeRun 1 f) ds'"
    and wire2: "gsrc ist = inner_in ds'"
      \<comment> \<open>eth_inner_input is the inner driver's source (SDF channel ddiode.2 -- eth_inner.2)\<close>
    and inner_tx: "gdst (inner.gloop ni ist) t \<noteq> gdst ist t"
      \<comment> \<open>eth_inner transmitted into transmit slot t\<close>
    and chan_fresh:  "\<And>k. slot_flags (gdst os k) = 0"
      \<comment> \<open>eth_outer_output drained before eth_outer ran\<close>
    and inner_fresh: "\<And>k. slot_flags (inner_in ds k) = 0"
      \<comment> \<open>eth_inner_input drained before the diode ran\<close>
  shows "\<exists>p. slot_flags (gsrc os p) \<noteq> RX_EMPTY \<and>
             delivers (gsrc os p) (gdst (inner.gloop ni ist) t) (slot_len (gsrc os p) - 4)"
proof -
  define TX where "TX = gdst (inner.gloop ni ist) t"
  \<comment> \<open>hop 3: eth_inner copied some ready inner-input slot ji into TX, verbatim\<close>
  from eth_inner_forwards[OF inner_tx] obtain ji where
    ji_ready: "slot_flags (gsrc ist ji) \<noteq> 0" and
    inner_hop: "delivers (gsrc ist ji) TX (slot_len (gsrc ist ji))"
    by (auto simp: TX_def)
  define INN where "INN = inner_in ds' ji"
  have INN_eq: "gsrc ist ji = INN" using wire2 by (simp add: INN_def)
  \<comment> \<open>the diode must have written ji (it was empty before, flagged now)\<close>
  have INN_ready: "slot_flags INN \<noteq> 0" using ji_ready INN_eq by simp
  have "inner_in ds' ji \<noteq> inner_in ds ji"
    using INN_ready inner_fresh by (auto simp: INN_def)
  \<comment> \<open>hop 2: the diode copied some occupied channel slot jc into ji, verbatim\<close>
  from diode_delivers[OF diode_run this] obtain jc where
    jc_occ: "slot_flags (outer_out ds jc) \<noteq> 0" and
    diode_hop: "delivers (outer_out ds jc) INN (slot_len (outer_out ds jc))"
    by (auto simp: INN_def)
  define CH where "CH = gdst (outer.gloop no os) jc"
  have CH_eq: "outer_out ds jc = CH" using wire1 by (simp add: CH_def)
  \<comment> \<open>eth_outer must have written jc (it was empty before, flagged now)\<close>
  have CH_occ: "slot_flags CH \<noteq> 0" using jc_occ CH_eq by simp
  have "gdst (outer.gloop no os) jc \<noteq> gdst os jc"
    using CH_occ chan_fresh by (auto simp: CH_def)
  \<comment> \<open>hop 1: eth_outer copied some filled NIC slot p into jc, FCS-stripped\<close>
  from eth_outer_forwards[OF this] obtain p where
    p_filled: "slot_flags (gsrc os p) \<noteq> RX_EMPTY" and
    outer_hop: "delivers (gsrc os p) CH (slot_len (gsrc os p) - 4)"
    by (auto simp: CH_def)
  \<comment> \<open>chain the three hops\<close>
  have h2: "delivers CH INN (slot_len CH)" using diode_hop CH_eq by simp
  have h3: "delivers INN TX (slot_len INN)" using inner_hop INN_eq by simp
  from end_to_end_forwarding[OF outer_hop h2 h3]
  have "delivers (gsrc os p) TX (slot_len (gsrc os p) - 4)" .
  with p_filled show ?thesis by (auto simp: TX_def)
qed

section \<open>Summary\<close>

text \<open>
  Verified (NIC modelled as a trusted DMA oracle; \<open>eth.c\<close> now in scope, on the
  forwarding path):

  \<^item> \<open>eth_outer_forwards\<close>: the outer receive handler only ever places, in the
    \<open>eth_outer_output\<close> channel, the first \<open>length-4\<close> bytes of a frame the public
    NIC delivered.
  \<^item> \<open>diode_delivers\<close>: the diode hop is verbatim (reused from \<open>DataDiodeImpl\<close>).
  \<^item> \<open>eth_inner_forwards\<close>: the inner channel handler transmits, verbatim, the
    payload of a channel slot the diode flagged.
  \<^item> \<open>pipeline_forwarding\<close>: composing the three, whatever the private NIC
    transmits is a verbatim \<open>length-4\<close> prefix of a frame the public NIC
    received -- end-to-end forwarding correctness.

  What this development costs, and the point of it.  Three protection domains
  modelled as three state machines; one shared locale to avoid duplicating the
  ring-drain proof across the two structurally identical drivers; one reused
  diode; and a hand-threaded composition (\<open>pipeline_forwarding\<close>) that names the
  three slot witnesses and the two freshness side-conditions explicitly.  The
  forwarding property is shallow -- "the bytes are copied unchanged" -- yet the
  baseline still requires deliberate locale engineering to share work and
  careful manual plumbing to compose.  This is the raw-Isabelle cost that the
  Duet pipeline targets: from a single CoreFi description of \<open>eth.c\<close>'s channel
  behaviour, the two drivers' models and their composition are obtained by
  construction, and a payload-preservation property of this shape is exactly
  the kind a data-independence / view-type argument discharges structurally.
\<close>

end
