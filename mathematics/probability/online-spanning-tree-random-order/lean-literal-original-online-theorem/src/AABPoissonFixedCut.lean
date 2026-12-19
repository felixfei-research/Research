import AABPoissonFixedRegionProduct
open MeasureTheory ProbabilityTheory Set Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

universe u
theorem infinite_configurations_split {I : Type*} {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : I → Measure X) (ν : I → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.infinitePi (fun i => (μ i).prod (ν i))).map
      (fun p => ((fun i => (p i).1), (fun i => (p i).2))) =
      (Measure.infinitePi μ).prod (Measure.infinitePi ν) := by
  let T : I ⊕ I → Type u := Sum.elim (fun _ => X) (fun _ => Y)
  letI (i : I ⊕ I) : MeasurableSpace (T i) := by cases i <;> dsimp [T] <;> infer_instance
  let K : (i : I ⊕ I) → Measure (T i) := fun i => match i with
    | .inl j => μ j
    | .inr j => ν j
  haveI (i : I ⊕ I) : IsProbabilityMeasure (K i) := by cases i <;> dsimp [K] <;> infer_instance
  let E := MeasurableEquiv.sumPiEquivProdPi T
  let L : (I → X × Y) → (I → X) × (I → Y) := fun p =>
    ((fun i => (p i).1), (fun i => (p i).2))
  have hL : Measurable L := (measurable_pi_lambda _ fun i =>
    measurable_fst.comp (measurable_pi_apply i)).prodMk (measurable_pi_lambda _ fun i =>
    measurable_snd.comp (measurable_pi_apply i))
  let A := Measure.infinitePi (fun i => (μ i).prod (ν i))
  let B := (Measure.infinitePi μ).prod (Measure.infinitePi ν)
  have key (s : Finset (I ⊕ I)) (t : (i : I ⊕ I) → Set (T i))
      (ht : ∀ i ∈ s, MeasurableSet (t i)) :
      E.symm ⁻¹' ((s : Set (I ⊕ I)).pi t) =
        ((s.toLeft : Set I).pi (fun i => t (.inl i))) ×ˢ
        ((s.toRight : Set I).pi (fun i => t (.inr i))) := by
    ext p
    change (∀ i ∈ s, E.symm p i ∈ t i) ↔
      (∀ i ∈ s.toLeft, p.1 i ∈ t (.inl i)) ∧ (∀ i ∈ s.toRight, p.2 i ∈ t (.inr i))
    constructor
    · intro h
      exact ⟨fun i hi => h (.inl i) (Finset.mem_toLeft.mp hi),
        fun i hi => h (.inr i) (Finset.mem_toRight.mp hi)⟩
    · rintro ⟨h,g⟩ (i|i) hi
      · exact h i (Finset.mem_toLeft.mpr hi)
      · exact g i (Finset.mem_toRight.mpr hi)
  have hB : B.map E.symm = Measure.infinitePi K := by
    apply Measure.eq_infinitePi
    intro s t ht
    have hp : MeasurableSet ((s : Set (I ⊕ I)).pi t) := .pi s.countable_toSet ht
    have hX i (hi : i∈s.toLeft) := ht (.inl i) (Finset.mem_toLeft.mp hi)
    have hY i (hi : i∈s.toRight) := ht (.inr i) (Finset.mem_toRight.mp hi)
    rw [Measure.map_apply E.symm.measurable hp, key s t ht]
    change ((Measure.infinitePi μ).prod (Measure.infinitePi ν)) _ = _
    rw [Measure.prod_prod, Measure.infinitePi_pi μ hX, Measure.infinitePi_pi ν hY,
      Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
    rfl
  have hA : (A.map L).map E.symm = Measure.infinitePi K := by
    rw [Measure.map_map E.symm.measurable hL]
    apply Measure.eq_infinitePi
    intro s t ht
    have hp : MeasurableSet ((s : Set (I ⊕ I)).pi t) := .pi s.countable_toSet ht
    have hX i (hi : i∈s.toLeft) := ht (.inl i) (Finset.mem_toLeft.mp hi)
    have hY i (hi : i∈s.toRight) := ht (.inr i) (Finset.mem_toRight.mp hi)
    let W (i : I) : Set (X × Y) :=
      (if i∈s.toLeft then t (.inl i) else Set.univ) ×ˢ
      (if i∈s.toRight then t (.inr i) else Set.univ)
    have hw i : MeasurableSet (W i) := by
      apply MeasurableSet.prod <;> split
      · exact hX _ ‹_›
      · exact MeasurableSet.univ
      · exact hY _ ‹_›
      · exact MeasurableSet.univ
    have hpW : (E.symm ∘ L) ⁻¹' ((s : Set (I ⊕ I)).pi t) =
        ((s.toLeft ∪ s.toRight : Finset I) : Set I).pi W := by
      rw [Set.preimage_comp, key s t ht]
      ext p
      change ((∀ i∈s.toLeft, (p i).1 ∈ t (.inl i)) ∧
        (∀ i∈s.toRight, (p i).2 ∈ t (.inr i))) ↔ ∀ i∈s.toLeft ∪ s.toRight,p i ∈ W i
      simp only [W,Set.mem_prod]
      constructor
      · rintro ⟨h,g⟩ i _
        constructor
        · split; exact h i ‹_›; exact Set.mem_univ _
        · split; exact g i ‹_›; exact Set.mem_univ _
      · intro h
        constructor
        · intro i hi
          simpa [hi] using (h i (Finset.mem_union_left _ hi)).1
        · intro i hi
          simpa [hi] using (h i (Finset.mem_union_right _ hi)).2
    rw [Measure.map_apply (E.symm.measurable.comp hL) hp, hpW]
    unfold A
    rw [Measure.infinitePi_pi _ (fun i _ => hw i), Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
    simp only [W,Measure.prod_prod,Finset.prod_mul_distrib]
    congr 1
    · rw [← Finset.prod_subset (Finset.subset_union_left : s.toLeft ⊆ s.toLeft ∪ s.toRight)
        (fun i _ hn => by simp [hn])]
      exact Finset.prod_congr rfl (fun i hi => by simp [hi,K] <;> rfl)
    · rw [← Finset.prod_subset (Finset.subset_union_right : s.toRight ⊆ s.toLeft ∪ s.toRight)
        (fun i _ hn => by simp [hn])]
      exact Finset.prod_congr rfl (fun i hi => by simp [hi,K] <;> rfl)
  change A.map L = B
  have C := congrArg (fun m : Measure ((i : I ⊕ I) → T i) => m.map E) (hA.trans hB.symm)
  simpa [Measure.map_map E.measurable E.symm.measurable, Function.comp_def] using C

local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def poissonTimeSplit {n : ℕ} (t : ℝ) : Fin 2 → Set (CheapPhysicalOffer n) :=
  ![{z | z.1 < t}, {z | t ≤ z.1}]

def poissonTimeSplitCounts {n : ℕ} (t : ℝ) (i : Fin 2) (p : UnboundedPoissonTape n)
    (q : PoissonHistoryQuery n) : ℕ :=
  poissonTapeCount (q.2.val ∩ poissonTimeSplit t i) (p q.1)

theorem poissonTimeSplit_measurable {n : ℕ} (t : ℝ) (i : Fin 2) :
    MeasurableSet (poissonTimeSplit (n:=n) t i) := by
  fin_cases i
  · exact measurableSet_lt measurable_fst measurable_const
  · exact measurableSet_le measurable_const measurable_fst

theorem poissonTimeSplit_disjoint {n : ℕ} (t : ℝ) :
    Set.PairwiseDisjoint Set.univ (poissonTimeSplit (n:=n) t) := by
  intro i _ j _ hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact Set.disjoint_left.mpr fun z hz hz' => (not_lt_of_ge (show t ≤ z.1 from hz')) (show z.1 < t from hz)
  · exact Set.disjoint_left.mpr fun z hz hz' => (not_lt_of_ge (show t ≤ z.1 from hz)) (show z.1 < t from hz')
  · exact (hij rfl).elim

theorem poissonTimeSplit_mass_nonzero {n : ℕ} (hn : 2≤n) {t : ℝ}
    (ht : 0<t) (ht' : t<1) (i : Fin 2) :
    cheapPhysicalClockFirstLaw n 1 n (poissonTimeSplit t i) ≠ 0 := by
  let ξ := normPoissonMeasure (poissonRawTime 1)
  let η := normPoissonMeasure (poissonRawLabelPrice n n)
  have hξ : ξ = (volume : Measure ℝ).restrict (Set.Ioc 0 1) := by
    unfold ξ normPoissonMeasure poissonRawTime
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  haveI : IsProbabilityMeasure (cheapPhysicalClockFirstLaw n 1 n) :=
    cheapPhysicalClockFirstLaw_probability hn (by norm_num) hn'
  haveI : SFinite η := by unfold η normPoissonMeasure poissonRawLabelPrice; infer_instance
  have H : (ξ.prod η) Set.univ = 1 := measure_univ (μ := cheapPhysicalClockFirstLaw n 1 n)
  rw [← Set.univ_prod_univ,Measure.prod_prod,hξ,Measure.restrict_apply_univ,Real.volume_Ioc] at H
  haveI : IsProbabilityMeasure η := ⟨by simpa using H⟩
  fin_cases i
  · have E0 : poissonTimeSplit (n:=n) t 0 =
       Set.Iio t ×ˢ (Set.univ : Set (CompleteEdge n × ℝ)) := by ext z; simp [poissonTimeSplit]
    change (ξ.prod η) (poissonTimeSplit t 0) ≠ 0
    rw [E0]
    rw [Measure.prod_prod, measure_univ, mul_one, hξ, Measure.restrict_apply measurableSet_Iio]
    have E : Set.Iio t ∩ Set.Ioc 0 1 = Set.Ioo 0 t := by
      ext x; simp only [Set.mem_inter_iff,Set.mem_Iio,Set.mem_Ioc,Set.mem_Ioo]
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,(h.2.trans ht').le⟩⟩
    rw [E,Real.volume_Ioo]
    simpa using ht
  · have E1 : poissonTimeSplit (n:=n) t 1 =
       Set.Ici t ×ˢ (Set.univ : Set (CompleteEdge n × ℝ)) := by ext z; simp [poissonTimeSplit]
    change (ξ.prod η) (poissonTimeSplit t 1) ≠ 0
    rw [E1]
    rw [Measure.prod_prod, measure_univ, mul_one, hξ, Measure.restrict_apply measurableSet_Ici]
    have E : Set.Ici t ∩ Set.Ioc 0 1 = Set.Icc t 1 := by
      ext x; simp only [Set.mem_inter_iff,Set.mem_Ici,Set.mem_Ioc,Set.mem_Icc]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ht.trans_le h.1,h.2⟩⟩
    rw [E,Real.volume_Icc]
    simpa using ht'

theorem unbounded_poisson_fixed_cut_configurations {n : ℕ} (hn : 2≤n) {t : ℝ}
    (ht : 0<t) (ht' : t<1) :
    IndepFun (poissonStrictPastCounts (n:=n) t) (poissonTimeSplitCounts (n:=n) t 1)
      (unboundedPoissonTapeLaw n hn) := by
  let U := {s : Set (CheapPhysicalOffer n) // MeasurableSet s}
  let r := cheapPoissonRate n 1 n
  let ν := cheapPhysicalClockFirstLaw n 1 n
  let S := poissonTimeSplit (n:=n) t
  let M (i : Fin 2) := (restrictedPoissonLaw r ν (S i)).map
    (fun p (q : U) => poissonTapeCount (q.val ∩ S i) p)
  let F (p : PoissonRectangleSample (CheapPhysicalOffer n)) :=
    ((fun q : U => poissonTapeCount (q.val ∩ S 0) p),
     (fun q : U => poissonTapeCount (q.val ∩ S 1) p))
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  haveI : IsProbabilityMeasure ν := cheapPhysicalClockFirstLaw_probability hn (by norm_num) hn'
  letI : IsProbabilityMeasure (unitPricePoissonStrip n) := unitPricePoissonStrip_probability hn
  have hs (i : Fin 2) : ν (S i) ≠ 0 := poissonTimeSplit_mass_nonzero hn ht ht' i
  have hm (i : Fin 2) : Measurable (fun p (q : U) => poissonTapeCount (q.val ∩ S i) p) :=
    measurable_pi_lambda _ fun q => poissonTapeCount_measurable _
      (q.property.inter (poissonTimeSplit_measurable t i))
  haveI (i : Fin 2) : IsProbabilityMeasure (M i) := by
    letI := restrictedPoissonLaw_probability r ν _ (hs i)
    exact Measure.isProbabilityMeasure_map (hm i).aemeasurable
  have hf : Measurable F := (hm 0).prodMk (hm 1)
  have H := poisson_two_region_configuration_product r ν S (poissonTimeSplit_measurable t)
    hs (poissonTimeSplit_disjoint t) (fun q : U => q.val) Subtype.property
  change (unitPricePoissonStrip n).map F = (M 0).prod (M 1) at H
  let A := unboundedPoissonTapeLaw n hn
  let V : (ℕ → ((U → ℕ) × (U → ℕ))) → (ℕ → U → ℕ) × (ℕ → U → ℕ) :=
    fun p => ((fun j => (p j).1), (fun j => (p j).2))
  let K : (ℕ → U → ℕ) → PoissonHistoryQuery n → ℕ := fun p q => p q.1 q.2
  have hv : Measurable V := (measurable_pi_lambda _ fun j =>
    measurable_fst.comp (measurable_pi_apply j)).prodMk (measurable_pi_lambda _ fun j =>
    measurable_snd.comp (measurable_pi_apply j))
  have hk : Measurable K := measurable_pi_lambda _ fun q =>
    (measurable_pi_apply q.2).comp (measurable_pi_apply q.1)
  have hh : Measurable (fun p : UnboundedPoissonTape n => fun j => F (p j)) :=
    measurable_pi_lambda _ fun j => hf.comp (measurable_pi_apply j)
  have H1 : A.map (fun p : UnboundedPoissonTape n => fun j => F (p j)) =
      Measure.infinitePi (fun _ : ℕ => (M 0).prod (M 1)) := by
    unfold A unboundedPoissonTapeLaw
    rw [Measure.infinitePi_map_pi (fun _ => unitPricePoissonStrip n) (fun _ => hf)]
    simp_rw [H]
  have H2 := congrArg (fun m => m.map V) H1
  dsimp only at H2
  rw [Measure.map_map hv hh, infinite_configurations_split] at H2
  have hi : IndepFun (fun p : (ℕ → U → ℕ) × (ℕ → U → ℕ) => K p.1)
      (fun p => K p.2) ((Measure.infinitePi fun _ : ℕ => M 0).prod
        (Measure.infinitePi fun _ : ℕ => M 1)) := indepFun_prod hk hk
  rw [← H2] at hi
  have hh' : Measurable (V ∘ (fun (p : UnboundedPoissonTape n) j => F (p j))) := hv.comp hh
  have ha : AEMeasurable (V ∘ (fun (p : UnboundedPoissonTape n) j => F (p j))) A :=
    hh'.aemeasurable
  haveI : IsProbabilityMeasure A := unboundedPoissonTapeLaw_probability hn
  haveI : IsProbabilityMeasure (A.map (V ∘ (fun (p : UnboundedPoissonTape n) j => F (p j)))) :=
    Measure.isProbabilityMeasure_map ha
  have hi' := (indepFun_iff_map_prod_eq_prod_map_map
    (hk.comp measurable_fst).aemeasurable (hk.comp measurable_snd).aemeasurable).mp hi
  rw [Measure.map_map ((hk.comp measurable_fst).prodMk (hk.comp measurable_snd)) hh',
    Measure.map_map (hk.comp measurable_fst) hh', Measure.map_map (hk.comp measurable_snd) hh'] at hi'
  exact (indepFun_iff_map_prod_eq_prod_map_map
    ((hk.comp measurable_fst).comp hh').aemeasurable
    ((hk.comp measurable_snd).comp hh').aemeasurable).mpr hi'


#print axioms unbounded_poisson_fixed_cut_configurations
#print axioms infinite_configurations_split
end AABFluid
