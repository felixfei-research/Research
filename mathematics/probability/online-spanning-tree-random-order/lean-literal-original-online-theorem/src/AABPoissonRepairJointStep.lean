import AABPoissonThinnedWaitLaw
open MeasureTheory MeasurableSpace ProbabilityTheory Set Filter Function Finset OnlineTreeControl SimpleGraph
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤

abbrev RawRepairArrival (n : ℕ) := ℝ × CheapPhysicalOffer n
abbrev RawRepairTape (n : ℕ) := ℕ → RawRepairArrival n

def firstEligibleExists {n : ℕ} (G : SimpleGraph (Fin n)) (p : RawRepairTape n) : Prop :=
  ∃ k, repairOfferEligible G (p k).2

def firstEligibleIndex {n : ℕ} (G : SimpleGraph (Fin n)) (p : RawRepairTape n) : ℕ :=
  if H : firstEligibleExists G p then Nat.find H else 0

theorem firstEligibleIndex_iff {n : ℕ} (G : SimpleGraph (Fin n)) (p : RawRepairTape n) (k : ℕ) :
    (firstEligibleExists G p ∧ firstEligibleIndex G p = k) ↔
      repairFirstEligibleAt G k (fun j => (p j).2) := by
  constructor
  · rintro ⟨h,rfl⟩
    simpa only [firstEligibleIndex,dif_pos h] using
      (show repairFirstEligibleAt G (Nat.find h) (fun j => (p j).2) from
        ⟨Nat.find_spec h,fun _ hlt => Nat.find_min h hlt⟩)
  · intro hk
    have h : firstEligibleExists G p := ⟨k,hk.1⟩
    refine ⟨h,?_⟩
    rw [firstEligibleIndex,dif_pos h]
    exact le_antisymm (Nat.find_min' h hk.1)
      (le_of_not_gt fun H => hk.2 _ H (Nat.find_spec h))

def repairFirstElapsed {n : ℕ} (G : SimpleGraph (Fin n)) (p : RawRepairTape n) : ℝ :=
  ∑ i : Fin (firstEligibleIndex G p+1), (p i.val).1

def repairAcceptedRawMark {n : ℕ} (G : SimpleGraph (Fin n)) (p : RawRepairTape n) :
    CheapPhysicalOffer n := (p (firstEligibleIndex G p)).2

def repairSelectedTail {n : ℕ} (G : SimpleGraph (Fin n)) (p : RawRepairTape n) : RawRepairTape n :=
  arrivalSuffix (firstEligibleIndex G p+1) p

def rawMarkedRepairTapeLaw {n : ℕ} (r : ℝ) (hr : 0<r) (ρ : Measure (CheapPhysicalOffer n))
    [IsProbabilityMeasure ρ] : Measure (RawRepairTape n) := by
  letI := isProbabilityMeasure_expMeasure hr
  exact Measure.infinitePi fun _ : ℕ => (expMeasure r).prod ρ

theorem rawMarkedRepairTape_unzip {n : ℕ} (r : ℝ) (hr : 0<r) (ρ : Measure (CheapPhysicalOffer n))
    [IsProbabilityMeasure ρ] :
    (rawMarkedRepairTapeLaw r hr ρ).map (fun p => ((fun i => (p i).1),(fun i => (p i).2))) =
      (rawGapTapeLaw r hr).prod (Measure.infinitePi fun _ : ℕ => ρ) := by
  letI := isProbabilityMeasure_expMeasure hr
  exact infinite_configurations_split (fun _ : ℕ => expMeasure r) (fun _ => ρ)

theorem repair_prefix_fixed_eligible {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (A : Set ℝ) (hA : MeasurableSet A) (B : Set (CheapPhysicalOffer n)) (hB : MeasurableSet B) :
    MeasurableSet[MeasurableSpace.comap (arrivalPrefix (X:=RawRepairArrival n) (k+1)) inferInstance]
      {p | (∑ i : Fin (k+1), (p i.val).1) ∈ A ∧
        repairFirstEligibleAt G k (fun j => (p j).2) ∧ (p k).2∈B} := by
  let E : Set (CheapPhysicalOffer n) := {z | repairOfferEligible G z}
  have hE : MeasurableSet E :=
    (MeasurableSpace.measurableSet_top (s:={e : CompleteEdge n |
      ¬G.Reachable e.val.1 e.val.2})).preimage (measurable_fst.comp measurable_snd)
  let T : Set (Fin (k+1)→RawRepairArrival n) :=
    (fun p => ∑ i, (p i).1) ⁻¹' A ∩
      (((fun p => (p (Fin.last k)).2) ⁻¹' (E ∩ B)) ∩
      ⋂ j : Fin k, (fun p => (p j.castSucc).2) ⁻¹' Eᶜ)
  have hT1 : Measurable (fun p : Fin (k+1)→RawRepairArrival n => ∑ i, (p i).1) :=
    Finset.measurable_sum _ fun i _ => measurable_fst.comp (measurable_pi_apply i)
  have hT : MeasurableSet T := (hA.preimage hT1).inter
    (((hE.inter hB).preimage (measurable_snd.comp (measurable_pi_apply (Fin.last k)))).inter
      (MeasurableSet.iInter fun j : Fin k => hE.compl.preimage
        (measurable_snd.comp (measurable_pi_apply j.castSucc))))
  refine ⟨T,hT,?_⟩
  ext p
  change ((∑ i : Fin (k+1), (p i.val).1)∈A ∧ ((p k).2∈E∩B) ∧
    arrivalPrefix (k+1) p ∈ ⋂ j : Fin k, (fun t : Fin (k+1)→RawRepairArrival n => (t j.castSucc).2) ⁻¹' Eᶜ) ↔ _
  simp only [Set.mem_iInter,Set.mem_preimage,Set.mem_compl_iff,arrivalPrefix,E,Set.mem_setOf_eq,
    repairFirstEligibleAt,Set.mem_inter_iff]
  constructor
  · rintro ⟨ha,⟨he,hb⟩,hh⟩
    exact ⟨ha,⟨he,fun j hj => hh ⟨j,hj⟩⟩,hb⟩
  · rintro ⟨ha,⟨he,hh⟩,hb⟩
    exact ⟨ha,⟨he,hb⟩,fun j => hh j.val j.isLt⟩

theorem repair_joint_elapsed_mark_fresh_tail {n : ℕ} (G : SimpleGraph (Fin n))
    (ρ : Measure (CheapPhysicalOffer n)) [IsProbabilityMeasure ρ]
    (hq : 0 < ρ {z | repairOfferEligible G z}) {r : ℝ} (hr : 0<r)
    (A : Set ℝ) (hA : MeasurableSet A) (B : Set (CheapPhysicalOffer n)) (hB : MeasurableSet B)
    (Q : Set (RawRepairTape n)) (hQ : MeasurableSet Q) :
    let q := (ρ {z | repairOfferEligible G z}).toReal
    let μ := rawMarkedRepairTapeLaw r hr ρ
    μ {p | firstEligibleExists G p ∧ repairFirstElapsed G p ∈ A ∧
       repairAcceptedRawMark G p ∈ B ∧ repairSelectedTail G p ∈ Q} =
      (expMeasure (r*q) A * (normPoissonMeasure (ρ.restrict {z | repairOfferEligible G z})) B) * μ Q := by
  intro q μ
  letI := isProbabilityMeasure_expMeasure hr
  letI : IsProbabilityMeasure ((expMeasure r).prod ρ) := inferInstance
  let S (k : ℕ) : Set (RawRepairTape n) :=
    {p | (∑ i : Fin (k+1), (p i.val).1) ∈ A ∧
        repairFirstEligibleAt G k (fun j => (p j).2) ∧ (p k).2∈B}
  let T (k : ℕ) := S k ∩ arrivalSuffix (k+1) ⁻¹' Q
  have hs (k : ℕ) : MeasurableSet[MeasurableSpace.comap
      (arrivalPrefix (X:=RawRepairArrival n) (k+1)) inferInstance] (S k) :=
    repair_prefix_fixed_eligible G k A hA B hB
  have hsm (k : ℕ) : MeasurableSet (S k) :=
    (measurable_iff_comap_le.mp (arrivalPrefix_measurable (X:=RawRepairArrival n) (k+1))) _ (hs k)
  have htm (k : ℕ) : MeasurableSet (T k) := (hsm k).inter (arrivalSuffix_measurable _ hQ)
  have hsd : Pairwise (Disjoint on S) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hi hj
    have HI := (firstEligibleIndex_iff G p i).mpr hi.2.1
    have HJ := (firstEligibleIndex_iff G p j).mpr hj.2.1
    exact hij (HI.2.symm.trans HJ.2)
  have htd : Pairwise (Disjoint on T) :=
    fun _ _ h => (hsd h).mono Set.inter_subset_left Set.inter_subset_left
  have he : {p | firstEligibleExists G p ∧ repairFirstElapsed G p ∈ A ∧
       repairAcceptedRawMark G p ∈ B ∧ repairSelectedTail G p ∈ Q} = ⋃ k,T k := by
    ext p
    constructor
    · rintro ⟨hp,ha,hb,hq⟩
      have H := (firstEligibleIndex_iff G p _).mp ⟨hp,rfl⟩
      exact Set.mem_iUnion.mpr ⟨firstEligibleIndex G p,⟨⟨ha,H,hb⟩,hq⟩⟩
    · intro hp
      obtain ⟨k,⟨ha,hk,hb⟩,ht⟩ := Set.mem_iUnion.mp hp
      have H := (firstEligibleIndex_iff G p k).mpr hk
      have E := H.2
      subst k
      exact ⟨H.1,ha,hb,ht⟩
  have hk (k : ℕ) : μ (T k) = μ (S k) * μ Q := by
    have U := (Indep_iff _ _ _).mp (iid_arrivalPrefix_indep_suffix ((expMeasure r).prod ρ) (k+1))
      (S k) (arrivalSuffix (k+1) ⁻¹' Q) (hs k) ⟨Q,hQ,rfl⟩
    rw [← Measure.map_apply (arrivalSuffix_measurable (k+1)) hQ, iid_arrivalSuffix_law] at U
    exact U
  rw [he,measure_iUnion htd htm]
  simp_rw [hk]
  rw [ENNReal.tsum_mul_right,← measure_iUnion hsd hsm]
  let W : Set ((ℕ→ℝ) × (ℕ→CheapPhysicalOffer n)) :=
    {p | ∃ k, finiteGapSum (k+1) (arrivalPrefix (k+1) p.1) ∈ A ∧
      repairFirstEligibleAt G k p.2 ∧ p.2 k∈B}
  let f : RawRepairTape n → (ℕ→ℝ) × (ℕ→CheapPhysicalOffer n) :=
    fun p => ((fun i => (p i).1),(fun i => (p i).2))
  have hf : Measurable f := (measurable_pi_lambda _ fun i =>
    measurable_fst.comp (measurable_pi_apply i)).prodMk (measurable_pi_lambda _ fun i =>
    measurable_snd.comp (measurable_pi_apply i))
  have hW : MeasurableSet W := by
    have E : W = ⋃ k : ℕ, ((finiteGapSum (k+1) ∘ arrivalPrefix (k+1)) ⁻¹' A) ×ˢ
        ({p : ℕ→CheapPhysicalOffer n | repairFirstEligibleAt G k p} ∩ (fun p => p k) ⁻¹' B) := by
      ext p
      simp [W,Function.comp_def]
    rw [E]
    exact MeasurableSet.iUnion fun k => (((finiteGapSum_measurable _).comp (arrivalPrefix_measurable _)) hA).prod
      (((measurable_iff_comap_le.mp (arrivalPrefix_measurable (X:=CheapPhysicalOffer n) (k+1))) _
        (repairFirstEligibleAt_prefix G k)).inter ((measurable_pi_apply k) hB))
  have hpre : f ⁻¹' W = ⋃ k,S k := by
    ext p; simp [f,W,S,finiteGapSum,arrivalPrefix]
  rw [← hpre, ← Measure.map_apply hf hW, rawMarkedRepairTape_unzip]
  exact congrArg (fun a => a * μ Q) (actual_first_eligible_elapsed_mark G ρ hq hr B hB A hA)

theorem firstEligibleExists_measurable {n : ℕ} (G : SimpleGraph (Fin n)) :
    MeasurableSet {p : RawRepairTape n | firstEligibleExists G p} := by
  let E : Set (CheapPhysicalOffer n) := {z | repairOfferEligible G z}
  have hE : MeasurableSet E :=
    (MeasurableSpace.measurableSet_top (s:={e : CompleteEdge n |
      ¬G.Reachable e.val.1 e.val.2})).preimage (measurable_fst.comp measurable_snd)
  have H : {p : RawRepairTape n | firstEligibleExists G p} =
      ⋃ k : ℕ, (fun p => (p k).2) ⁻¹' E := by ext p; simp [firstEligibleExists,E]
  rw [H]
  exact MeasurableSet.iUnion fun k => hE.preimage (measurable_snd.comp (measurable_pi_apply k))

theorem firstEligibleIndex_measurable {n : ℕ} (G : SimpleGraph (Fin n)) :
    Measurable (firstEligibleIndex G) := by
  apply measurable_to_countable'
  intro k
  have hs : MeasurableSet {p : RawRepairTape n | repairFirstEligibleAt G k (fun j => (p j).2)} := by
    have h := repair_prefix_fixed_eligible G k Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ
    have := (measurable_iff_comap_le.mp (arrivalPrefix_measurable (X:=RawRepairArrival n) (k+1))) _ h
    simpa using this
  have E : firstEligibleIndex G ⁻¹' {k} =
      {p | repairFirstEligibleAt G k (fun j => (p j).2)} ∪
        (if k=0 then {p | firstEligibleExists G p}ᶜ else ∅) := by
    ext p
    by_cases H : firstEligibleExists G p
    · have hH := firstEligibleIndex_iff G p k
      simp [H,Set.mem_preimage,Set.mem_union,Set.mem_setOf_eq,Set.mem_compl_iff] at hH ⊢
      exact hH
    · have hH (h : repairFirstEligibleAt G k (fun j => (p j).2)) : False := H ⟨k,h.1⟩
      by_cases k0 : k=0 <;> simp [firstEligibleIndex,H,k0,eq_comm]
      exact hH
  rw [E]
  exact hs.union (by split; exact (firstEligibleExists_measurable G).compl; exact MeasurableSet.empty)

theorem repairFirstReadout_measurable {n : ℕ} (G : SimpleGraph (Fin n)) :
    Measurable (fun p => ((repairFirstElapsed G p,repairAcceptedRawMark G p),repairSelectedTail G p)) := by
  let returnOf (k : ℕ) (p : RawRepairTape n) :=
    (((∑ i : Fin (k+1), (p i.val).1),(p k).2),arrivalSuffix (k+1) p)
  have hM (k : ℕ) : Measurable (returnOf k) := by
    refine (Measurable.prodMk ?_ ?_).prodMk (arrivalSuffix_measurable _)
    · exact Finset.measurable_sum _ fun i _ => measurable_fst.comp (measurable_pi_apply i.val)
    · exact measurable_snd.comp (measurable_pi_apply k)
  exact poisson_measurable_finite_choice (firstEligibleIndex G)
    (fun k => (measurableSet_singleton k).preimage (firstEligibleIndex_measurable G)) returnOf hM

theorem firstEligibleExists_ae_raw_marked {n : ℕ} (G : SimpleGraph (Fin n))
    (ρ : Measure (CheapPhysicalOffer n)) [IsProbabilityMeasure ρ]
    (hq : 0 < ρ {z | repairOfferEligible G z}) {r : ℝ} (hr : 0<r) :
    ∀ᵐ p ∂rawMarkedRepairTapeLaw r hr ρ, firstEligibleExists G p := by
  let P := rawMarkedRepairTapeLaw r hr ρ
  let f : RawRepairTape n → (ℕ→ℝ) × (ℕ→CheapPhysicalOffer n) :=
    fun p => ((fun i => (p i).1),(fun i => (p i).2))
  have hf : Measurable f := (measurable_pi_lambda _ fun i =>
    measurable_fst.comp (measurable_pi_apply i)).prodMk (measurable_pi_lambda _ fun i =>
    measurable_snd.comp (measurable_pi_apply i))
  letI : IsProbabilityMeasure (rawGapTapeLaw r hr) := by
    unfold rawGapTapeLaw
    letI := isProbabilityMeasure_expMeasure hr
    infer_instance
  have HE : P.map (Prod.snd ∘ f) = Measure.infinitePi (fun _ : ℕ => ρ) := by
    rw [← Measure.map_map measurable_snd hf,rawMarkedRepairTape_unzip,
      Measure.map_snd_prod,measure_univ,one_smul]
  let V : Set (ℕ → CheapPhysicalOffer n) := {p | ∃ k, repairOfferEligible G (p k)}
  have hV : MeasurableSet V := by
    have hE : MeasurableSet {z : CheapPhysicalOffer n | repairOfferEligible G z} :=
      (MeasurableSpace.measurableSet_top (s:={e : CompleteEdge n |
        ¬G.Reachable e.val.1 e.val.2})).preimage (measurable_fst.comp measurable_snd)
    have E : V = ⋃ k : ℕ, (fun p => p k) ⁻¹' {z | repairOfferEligible G z} := by ext p; simp [V]
    rw [E]
    exact MeasurableSet.iUnion fun k => hE.preimage (measurable_pi_apply k)
  apply (ae_map_iff ((measurable_snd.comp hf).aemeasurable) hV).mp
  rw [HE]
  exact (repair_first_eligible_exists_ae G ρ hq).mono fun p h =>
    ⟨h.choose,h.choose_spec.1⟩

theorem repair_first_joint_readout_law {n : ℕ} (G : SimpleGraph (Fin n))
    (ρ : Measure (CheapPhysicalOffer n)) [IsProbabilityMeasure ρ]
    (hq : 0 < ρ {z | repairOfferEligible G z}) {r : ℝ} (hr : 0<r) :
    let q := (ρ {z | repairOfferEligible G z}).toReal
    let μ := rawMarkedRepairTapeLaw r hr ρ
    μ.map (fun p => ((repairFirstElapsed G p,repairAcceptedRawMark G p),repairSelectedTail G p)) =
      ((expMeasure (r*q)).prod (normPoissonMeasure (ρ.restrict {z | repairOfferEligible G z}))).prod μ := by
  intro q μ
  let R (p : RawRepairTape n) :=
    ((repairFirstElapsed G p,repairAcceptedRawMark G p),repairSelectedTail G p)
  let E := {z : CheapPhysicalOffer n | repairOfferEligible G z}
  haveI : IsProbabilityMeasure (expMeasure (r*q)) :=
    isProbabilityMeasure_expMeasure (mul_pos hr (ENNReal.toReal_pos_iff.mpr ⟨hq,measure_lt_top _ _⟩))
  haveI : IsProbabilityMeasure (normPoissonMeasure (ρ.restrict E)) :=
    normPoissonMeasure_probability _ (by rw [Measure.restrict_apply_univ]; exact hq.ne')
  haveI : IsProbabilityMeasure μ := by
    unfold μ rawMarkedRepairTapeLaw
    letI := isProbabilityMeasure_expMeasure hr
    infer_instance
  symm
  apply Measure.prod_eq_generateFrom generateFrom_prod generateFrom_measurableSet
    (isPiSystem_measurableSet.prod isPiSystem_measurableSet) isPiSystem_measurableSet
    ((expMeasure (r*q)).toFiniteSpanningSetsIn.prod
      (normPoissonMeasure (ρ.restrict E)).toFiniteSpanningSetsIn) μ.toFiniteSpanningSetsIn
  rintro _ ⟨A,hA,B,hB,rfl⟩ Q hQ
  have hAm : MeasurableSet A := hA
  have hBm : MeasurableSet B := hB
  have hQm : MeasurableSet Q := hQ
  change μ.map R ((A ×ˢ B) ×ˢ Q) = _ * μ Q
  rw [Measure.map_apply (repairFirstReadout_measurable G) ((hAm.prod hBm).prod hQm), Measure.prod_prod]
  have HH := repair_joint_elapsed_mark_fresh_tail G ρ hq hr A hA B hB Q hQ
  change μ (R ⁻¹' ((A ×ˢ B) ×ˢ Q)) = _
  have aeH : ∀ᵐ p ∂μ,firstEligibleExists G p := firstEligibleExists_ae_raw_marked G ρ hq hr
  have H : (R ⁻¹' ((A ×ˢ B) ×ˢ Q)) =ᵐ[μ]
      {p | firstEligibleExists G p ∧ repairFirstElapsed G p ∈ A ∧
        repairAcceptedRawMark G p ∈ B ∧ repairSelectedTail G p ∈ Q} := by
    filter_upwards [aeH] with p hp
    apply propext
    change ((repairFirstElapsed G p ∈ A ∧ repairAcceptedRawMark G p ∈ B) ∧ repairSelectedTail G p ∈ Q) ↔
      (firstEligibleExists G p ∧ repairFirstElapsed G p ∈ A ∧ repairAcceptedRawMark G p ∈ B ∧ repairSelectedTail G p ∈ Q)
    simp [hp,and_assoc]
  rw [measure_congr H]
  exact HH

#print axioms repair_first_joint_readout_law
#print axioms repair_joint_elapsed_mark_fresh_tail
end AABFluid
