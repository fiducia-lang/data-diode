theory DataDiodeDMA
  imports DataDiodeImpl
begin

section \<open>Overview\<close>

text \<open>
  A device-DMA model of the data diode, answering the question the Part-II
  model (\<^file>\<open>DataDiodeImpl.thy\<close>) assumes away: what can a bus-mastering NIC
  do if it is NOT confined to the memory regions the SDF maps to its driver?

  Part II models each driver adversary as confined to its SDF mappings.  That
  confinement covers only CPU-issued accesses, which the MMU and the seL4
  capability system govern.  Device DMA bypasses the MMU: a NIC accesses
  PHYSICAL memory using whatever address its driver programmed into the
  descriptor ring (\<open>eth.c\<close>: \<open>eth->erdsr = ring_buffer_paddr\<close>,
  \<open>rbd[i].addr = packet_buffer_paddr + \<dots>\<close>).  The only thing that can confine
  DMA is an IOMMU (the SMMU on ARM), and only if the kernel programs it.  The
  SDF \<open>datadiode.system\<close> configures no SMMU.

  We model physical memory as a flat address space and parameterise every DMA
  step by a confinement predicate \<^term>\<open>C :: pd \<Rightarrow> nat \<Rightarrow> bool\<close> (the IOMMU
  policy: may PD \<open>p\<close>'s device touch physical address \<open>a\<close>?).  We then prove:

  \<^item> \<open>smmu_prevents_exfiltration\<close>: under the SMMU policy that confines a NIC to
    the regions the SDF maps to its PD, the secret never reaches the external
    wire;
  \<^item> \<open>no_smmu_allows_exfiltration\<close>: under the unconstrained policy
    \<^term>\<open>\<lambda>_ _. True\<close>, there is a concrete run that exfiltrates the secret;
  \<^item> \<open>exfiltration_iff_unconfined\<close>: confidentiality of the diode is therefore
    equivalent to DMA being confined.

  The model is deliberately minimal: it captures only the DMA read-and-transmit
  path, because that is the whole question.  It reuses the protection domains
  \<^typ>\<open>pd\<close>, the memory regions \<^typ>\<open>mr\<close> and the SDF mapping \<^const>\<open>pd_maps\<close>
  from \<^file>\<open>DataDiodeImpl.thy\<close>.
\<close>

section \<open>State\<close>

text \<open>Physical memory and the attacker's view (the set of values seen on the
  external wire, i.e. transmitted by the outer NIC).  Declared at theory level
  because Isabelle records cannot be introduced inside a locale; it does not
  depend on the locale parameters.\<close>

record dma_state =
  pmem :: "nat \<Rightarrow> nat"
  wire :: "nat set"

definition s0 :: dma_state where
  "s0 = \<lparr>pmem = (\<lambda>_. 0), wire = {}\<rparr>"

section \<open>The model\<close>

text \<open>
  Parameters of the locale:

  \<^item> \<open>addr_of\<close>: the physical address set occupied by each memory region.  The
    only assumption is that distinct regions occupy disjoint physical ranges
    \<comment> \<open>Microkit allocates regions at distinct physical addresses\<close>;
  \<^item> \<open>secret\<close>: a distinguished nonzero value standing for an internal-network
    payload (the thing the diode must keep on the inside).
\<close>

locale dma_model =
  fixes addr_of :: "mr \<Rightarrow> nat set"
    and secret :: nat
  assumes regions_disjoint: "\<And>r r'. r \<noteq> r' \<Longrightarrow> addr_of r \<inter> addr_of r' = {}"
      and secret_nonzero: "secret \<noteq> 0"
begin

text \<open>The physical addresses an outer-side NIC legitimately owns (everything
  the SDF maps to \<open>eth_outer\<close>), and the addresses holding internal payloads
  (the \<open>packet_buffer_inner\<close> region, which the SDF maps only to \<open>eth_inner\<close>).\<close>

definition outer_addrs :: "nat set" where
  "outer_addrs = (\<Union>r \<in> pd_maps EthOuter. addr_of r)"

definition inner_secret_addrs :: "nat set" where
  "inner_secret_addrs = addr_of PacketBufferInner"

text \<open>An SDF fact: the internal packet buffer is not mapped to the outer
  driver (read straight off \<^const>\<open>pd_maps\<close>).\<close>

lemma pbi_not_outer: "PacketBufferInner \<notin> pd_maps EthOuter"
  by simp

text \<open>Hence the outer NIC's legitimate addresses are disjoint from the
  internal secret's addresses.\<close>

lemma sides_disjoint: "outer_addrs \<inter> inner_secret_addrs = {}"
proof -
  have "\<And>x. x \<in> outer_addrs \<Longrightarrow> x \<in> inner_secret_addrs \<Longrightarrow> False"
  proof -
    fix x assume "x \<in> outer_addrs" and xin: "x \<in> inner_secret_addrs"
    then obtain r where r: "r \<in> pd_maps EthOuter" "x \<in> addr_of r"
      unfolding outer_addrs_def by auto
    have "r \<noteq> PacketBufferInner" using r(1) pbi_not_outer by auto
    then have "addr_of r \<inter> addr_of PacketBufferInner = {}"
      by (rule regions_disjoint)
    with r(2) xin show False unfolding inner_secret_addrs_def by auto
  qed
  then show ?thesis by auto
qed

text \<open>The IOMMU policies.  \<open>smmu_confine\<close> is what a correctly programmed SMMU
  enforces: a device may DMA only addresses in regions the SDF maps to its
  PD.  The unconstrained policy is \<^term>\<open>\<lambda>_ _. True\<close> (no SMMU).\<close>

definition smmu_confine :: "pd \<Rightarrow> nat \<Rightarrow> bool" where
  "smmu_confine p a \<longleftrightarrow> (\<exists>r \<in> pd_maps p. a \<in> addr_of r)"

lemma smmu_outer: "smmu_confine EthOuter a \<Longrightarrow> a \<in> outer_addrs"
  unfolding smmu_confine_def outer_addrs_def by auto

subsection \<open>Transitions\<close>

text \<open>Two transitions, parameterised by the IOMMU policy \<open>C\<close>:

  \<^item> \<open>store_secret\<close>: the internal network / inner driver writes the secret into
    an internal payload address (legitimate inner-side activity);
  \<^item> \<open>tx\<close>: the outer NIC DMA-reads physical address \<open>a\<close> and transmits it on the
    external wire; permitted only when the policy \<open>C\<close> allows the outer NIC to
    touch \<open>a\<close>.
\<close>

inductive dma_step :: "(pd \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> dma_state \<Rightarrow> dma_state \<Rightarrow> bool"
  for C where
  store_secret:
    "a \<in> inner_secret_addrs \<Longrightarrow>
     dma_step C s (s\<lparr>pmem := (pmem s)(a := secret)\<rparr>)"
| tx:
    "C EthOuter a \<Longrightarrow>
     dma_step C s (s\<lparr>wire := insert (pmem s a) (wire s)\<rparr>)"

inductive dma_reach :: "(pd \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> dma_state \<Rightarrow> dma_state \<Rightarrow> bool"
  for C where
  refl: "dma_reach C s s"
| step: "dma_step C s s' \<Longrightarrow> dma_reach C s' s'' \<Longrightarrow> dma_reach C s s''"

section \<open>Confinement implies confidentiality\<close>

text \<open>Invariant: the secret value occurs in memory only at internal addresses,
  and never appears on the external wire.\<close>

definition no_secret_outside :: "dma_state \<Rightarrow> bool" where
  "no_secret_outside s \<longleftrightarrow> (\<forall>a. pmem s a = secret \<longrightarrow> a \<in> inner_secret_addrs)"

definition J :: "dma_state \<Rightarrow> bool" where
  "J s \<longleftrightarrow> no_secret_outside s \<and> secret \<notin> wire s"

lemma J0: "J s0"
  using secret_nonzero by (simp add: J_def no_secret_outside_def s0_def)

lemma J_step:
  assumes "dma_step smmu_confine s s'" and "J s"
  shows "J s'"
  using assms
proof (induction rule: dma_step.induct)
  case (store_secret a s)
  then show ?case by (auto simp: J_def no_secret_outside_def)
next
  case (tx a s)
  have "a \<in> outer_addrs" using tx.hyps smmu_outer by simp
  then have "a \<notin> inner_secret_addrs" using sides_disjoint by auto
  then have "pmem s a \<noteq> secret"
    using tx.prems by (auto simp: J_def no_secret_outside_def)
  then show ?case using tx.prems by (auto simp: J_def no_secret_outside_def)
qed

lemma J_reach:
  assumes "dma_reach smmu_confine s s'"
  shows "J s \<longrightarrow> J s'"
  using assms
proof (induction rule: dma_reach.induct)
  case (refl s) show ?case by simp
next
  case (step s s' s'')
  show ?case using step.IH J_step[OF step.hyps(1)] by blast
qed

theorem smmu_prevents_exfiltration:
  assumes "dma_reach smmu_confine s0 s"
  shows "secret \<notin> wire s"
  using J_reach[OF assms] J0 unfolding J_def by blast

section \<open>No confinement allows exfiltration\<close>

text \<open>With no SMMU, a compromised outer NIC programs its descriptor with an
  internal physical address and DMA-reads the secret straight onto the wire.
  Two steps suffice.\<close>

theorem no_smmu_allows_exfiltration:
  assumes "a \<in> inner_secret_addrs"
  shows "\<exists>s. dma_reach (\<lambda>_ _. True) s0 s \<and> secret \<in> wire s"
proof -
  let ?s1 = "s0\<lparr>pmem := (pmem s0)(a := secret)\<rparr>"
  let ?s2 = "?s1\<lparr>wire := insert (pmem ?s1 a) (wire ?s1)\<rparr>"
  have st1: "dma_step (\<lambda>_ _. True) s0 ?s1"
    by (rule dma_step.store_secret[OF assms])
  have st2: "dma_step (\<lambda>_ _. True) ?s1 ?s2"
    by (rule dma_step.tx) simp
  have reach: "dma_reach (\<lambda>_ _. True) s0 ?s2"
    by (rule dma_reach.step[OF st1 dma_reach.step[OF st2 dma_reach.refl]])
  have "secret \<in> wire ?s2" by simp
  with reach show ?thesis by blast
qed

section \<open>The diode property is equivalent to DMA confinement\<close>

text \<open>Putting the two halves together: as long as the internal payload region
  is nonempty (it is \<comment> \<open>it holds packets\<close>), the secret can leak under the
  unconstrained policy and cannot leak under the SMMU policy.  The diode's
  confidentiality is exactly the SMMU assumption.\<close>

corollary exfiltration_iff_unconfined:
  assumes "inner_secret_addrs \<noteq> {}"
  shows "(\<exists>s. dma_reach (\<lambda>_ _. True) s0 s \<and> secret \<in> wire s)
       \<and> (\<forall>s. dma_reach smmu_confine s0 s \<longrightarrow> secret \<notin> wire s)"
proof
  from assms obtain a where "a \<in> inner_secret_addrs" by auto
  then show "\<exists>s. dma_reach (\<lambda>_ _. True) s0 s \<and> secret \<in> wire s"
    by (rule no_smmu_allows_exfiltration)
next
  show "\<forall>s. dma_reach smmu_confine s0 s \<longrightarrow> secret \<notin> wire s"
    using smmu_prevents_exfiltration by blast
qed

end  \<comment> \<open>locale dma_model\<close>

section \<open>The assumptions are satisfiable\<close>

text \<open>A trivial concrete layout (each region a distinct singleton physical
  address, secret = 1) discharges the locale, so the theorems above are not
  vacuous.\<close>

primrec ridx :: "mr \<Rightarrow> nat" where
  "ridx RingBufferOuter   = 0"
| "ridx RingBufferInner   = 1"
| "ridx PacketBufferOuter = 2"
| "ridx PacketBufferInner = 3"
| "ridx Eth0              = 4"
| "ridx Eth1              = 5"
| "ridx EthClk            = 6"
| "ridx EthOuterOutput    = 7"
| "ridx EthOuterInput     = 8"
| "ridx EthInnerOutput    = 9"
| "ridx EthInnerInput     = 10"

lemma ridx_inj: "r \<noteq> r' \<Longrightarrow> ridx r \<noteq> ridx r'"
  by (cases r; cases r'; simp)

interpretation dma_example: dma_model "\<lambda>r. {ridx r}" 1
  by unfold_locales (auto dest: ridx_inj)

text \<open>And in that instance exfiltration really is reachable without an SMMU:
  \<open>PacketBufferInner\<close> maps to \<open>{3}\<close>, which is nonempty.  (\<open>s0\<close> and \<open>wire\<close> are
  theory-level, so they are not locale-qualified.)\<close>

lemma "\<exists>s. dma_example.dma_reach (\<lambda>_ _. True) s0 s \<and> (1::nat) \<in> wire s"
proof -
  have "dma_example.inner_secret_addrs \<noteq> {}"
    by (simp add: dma_example.inner_secret_addrs_def)
  from dma_example.exfiltration_iff_unconfined[OF this] show ?thesis by blast
qed

end
