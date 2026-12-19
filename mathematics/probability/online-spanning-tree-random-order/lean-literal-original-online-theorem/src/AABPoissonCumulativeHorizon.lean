import AABPoissonCanonicalStoppedCost
open MeasureTheory MeasurableSpace ProbabilityTheory Set Filter Function Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1000000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤

theorem raw_gap_prefix_next_law {r : ℝ} (hr : 0<r) (k : ℕ) :
    (rawGapTapeLaw r hr).map (fun p => (arrivalPrefix k p,p k)) =
      (Measure.pi fun _ : Fin k => expMeasure r).prod (expMeasure r) := by
  letI := isProbabilityMeasure_expMeasure hr
  let P := rawGapTapeLaw r hr
  haveI : IsProbabilityMeasure P := by unfold P rawGapTapeLaw; infer_instance
  have h := iid_arrivalPrefix_indep_suffix (expMeasure r) k
  have h' : IndepFun (arrivalPrefix k) (fun p : ℕ→ℝ => p k) P := by
    have H := h.comp measurable_id (measurable_pi_apply (0:ℕ))
    change IndepFun (id ∘ arrivalPrefix k) (((fun x : ℕ→ℝ => x 0)) ∘ arrivalSuffix k) P at H
    simpa [Function.comp_def,arrivalSuffix] using H
  have H := (indepFun_iff_map_prod_eq_prod_map_map (arrivalPrefix_measurable k).aemeasurable
    (measurable_pi_apply k).aemeasurable).mp h'
  rw [raw_gap_prefix_measure hr k] at H
  have hEval : P.map (fun p => p k) = expMeasure r :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure r) k).map_eq
  rw [hEval] at H
  exact H

def rawClockHorizonSlice (k : ℕ) (T : ℝ) : Set (ℕ→ℝ) :=
  {p | arrivalPrefix (k+1) p ∈ arrivalGapHorizon k T ∧
    T-arrivalCumulative (arrivalPrefix (k+1) p) (Fin.last k) < p (k+1)}

theorem rawClockHorizonSlice_measurable (k : ℕ) (T : ℝ) :
    MeasurableSet (rawClockHorizonSlice k T) :=
  ((arrivalPrefix_measurable (k+1)) (arrivalGapHorizon_measurable k T)).inter
    (measurableSet_lt (measurable_const.sub
      ((measurable_pi_apply (Fin.last k)).comp
        ((arrivalCumulative_lebesgue_preserving (k+1)).measurable.comp (arrivalPrefix_measurable (k+1)))))
      (measurable_pi_apply (k+1)))

theorem rawClockHorizonSlice_ordered_law {r : ℝ} (hr : 0<r) (k : ℕ) (T : ℝ) :
    ((rawGapTapeLaw r hr).restrict (rawClockHorizonSlice k T)).map
      (arrivalCumulative ∘ arrivalPrefix (k+1)) =
        ENNReal.ofReal (r^(k+1)*Real.exp (-(r*T))) • volume.restrict (arrivalTimeSimplex k T) := by
  letI := isProbabilityMeasure_expMeasure hr
  let P := rawGapTapeLaw r hr
  let Q := Measure.pi (fun _ : Fin (k+1) => expMeasure r)
  let R (p : ℕ→ℝ) := (arrivalPrefix (k+1) p,p (k+1))
  let H (x : Fin (k+1)→ℝ) := T-arrivalCumulative x (Fin.last k)
  let S : Set ((Fin (k+1)→ℝ)×ℝ) := {p | p.1 ∈ arrivalGapHorizon k T ∧ H p.1 < p.2}
  have hR : Measurable R := (arrivalPrefix_measurable _).prodMk (measurable_pi_apply _)
  have hH : Measurable H := measurable_const.sub
    ((measurable_pi_apply _).comp (arrivalCumulative_lebesgue_preserving _).measurable)
  have hS : MeasurableSet S :=
    (measurable_fst (arrivalGapHorizon_measurable _ _)).inter
      (measurableSet_lt (hH.comp measurable_fst) measurable_snd)
  have hRmap : P.map R = Q.prod (expMeasure r) := raw_gap_prefix_next_law hr (k+1)
  have E : ((P.restrict (rawClockHorizonSlice k T)).map (arrivalPrefix (k+1))) =
      (Q.restrict (arrivalGapHorizon k T)).withDensity (fun x => expMeasure r (Ioi (H x))) := by
    change (P.restrict (R ⁻¹' S)).map (Prod.fst ∘ R) = _
    rw [← Measure.map_map measurable_fst hR,← Measure.restrict_map hR hS,hRmap]
    ext A hA
    rw [Measure.map_apply measurable_fst hA,Measure.restrict_apply (measurable_fst hA),
      Measure.prod_apply ((measurable_fst hA).inter hS), withDensity_apply _ hA,
      Measure.restrict_restrict hA]
    have Hsec (x : Fin (k+1)→ℝ) :
        expMeasure r (Prod.mk x ⁻¹' (Prod.fst ⁻¹' A ∩ S)) =
          ((A ∩ arrivalGapHorizon k T).indicator (fun x => expMeasure r (Ioi (H x)))) x := by
      by_cases hx : x ∈ A ∩ arrivalGapHorizon k T
      · have HH : Prod.mk x ⁻¹' (Prod.fst ⁻¹' A ∩ S) = Ioi (H x) := by
          ext v
          change (x∈A ∧ (x∈arrivalGapHorizon k T ∧ H x<v)) ↔ H x<v
          simp [hx.1,hx.2]
        rw [HH,Set.indicator_of_mem hx]
      · have HH : Prod.mk x ⁻¹' (Prod.fst ⁻¹' A ∩ S) = ∅ := by
          ext v
          change (x∈A ∧ (x∈arrivalGapHorizon k T ∧ H x<v)) ↔ v∈(∅ : Set ℝ)
          exact ⟨fun h => (hx ⟨h.1,h.2.1⟩).elim, False.elim⟩
        rw [HH,measure_empty,Set.indicator_of_notMem hx]
    simp_rw [Hsec]
    rw [lintegral_indicator (hA.inter (arrivalGapHorizon_measurable _ _))]
  change ((P.restrict (rawClockHorizonSlice k T)).map (arrivalCumulative ∘ arrivalPrefix (k+1))) = _
  rw [← Measure.map_map (arrivalCumulative_lebesgue_preserving _).measurable (arrivalPrefix_measurable _),E]
  exact iid_arrival_times_janossy k hr

def rawFiniteMarkedWindow {Y : Type*} (k : ℕ)
    (p : (ℕ→ℝ) × (ℕ→Y)) : (Fin (k+1)→ℝ) × (Fin (k+1)→Y) :=
  (arrivalCumulative (arrivalPrefix (k+1) p.1),arrivalPrefix (k+1) p.2)

theorem rawFiniteMarkedWindow_measurable {Y : Type*} [MeasurableSpace Y] (k : ℕ) :
    Measurable (rawFiniteMarkedWindow (Y:=Y) k) :=
  (((arrivalCumulative_lebesgue_preserving _).measurable.comp (arrivalPrefix_measurable _)).comp
    measurable_fst).prodMk ((arrivalPrefix_measurable _).comp measurable_snd)

theorem constant_iid_prefix_map {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => ν)).map (arrivalPrefix (X:=Y) k) =
      Measure.pi (fun _ : Fin k => ν) := by
  let R := Finset.range k
  let E : ↥R ≃ Fin k :=
    { toFun := fun i => ⟨i.val,Finset.mem_range.mp i.property⟩
      invFun := fun i => ⟨i.val,Finset.mem_range.mpr i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let H := MeasurableEquiv.piCongrLeft (fun _ : Fin k => Y) E
  have hH : (Measure.pi (fun _ : R => ν)).map H = Measure.pi (fun _ : Fin k => ν) :=
    (measurePreserving_piCongrLeft (fun _ : Fin k => ν) E).map_eq
  rw [← hH,← Measure.infinitePi_map_restrict (fun _ : ℕ => ν),
    Measure.map_map H.measurable (measurable_pi_lambda _ fun i : R => measurable_pi_apply i.val)]
  rfl

theorem rawMarkedHorizonSlice_law {Y : Type} [MeasurableSpace Y] (marks : Measure Y)
    [IsProbabilityMeasure marks] {r : ℝ} (hr : 0<r) (k : ℕ) (T : ℝ) :
    (((rawGapTapeLaw r hr).prod (Measure.infinitePi fun _ : ℕ => marks)).restrict
      (rawClockHorizonSlice k T ×ˢ Set.univ)).map (rawFiniteMarkedWindow k) =
        janossyIndependentMarks marks k r T := by
  letI := isProbabilityMeasure_expMeasure hr
  haveI : IsProbabilityMeasure (rawGapTapeLaw r hr) := by unfold rawGapTapeLaw; infer_instance
  let Tmap := arrivalCumulative ∘ arrivalPrefix (X:=ℝ) (k+1)
  have hTmap : Measurable Tmap :=
    (arrivalCumulative_lebesgue_preserving _).measurable.comp (arrivalPrefix_measurable _)
  have E : (rawFiniteMarkedWindow (Y:=Y) k) =
      Prod.map Tmap (arrivalPrefix (k+1)) := rfl
  rw [E, ← Measure.prod_restrict, Measure.restrict_univ,
    ← Measure.map_prod_map _ _ hTmap (arrivalPrefix_measurable _),
    constant_iid_prefix_map]
  have H := rawClockHorizonSlice_ordered_law hr k T
  unfold janossyIndependentMarks
  rw [iid_arrival_times_janossy _ hr]
  rw [H]

/-- The actual raw infinite tapes, read only through a single horizon slice,
have exactly the finite PPP weighted law for every symmetric configuration test. -/
theorem rawMarkedHorizonSlice_matches_PPP {Y : Type} [MeasurableSpace Y] (marks : Measure Y)
    [IsProbabilityMeasure marks] {r T : ℝ} (hr : 0<r) (hT : 0<T) (k : ℕ)
    (F : (Fin (k+1)→ℝ×Y)→ℝ≥0∞) (hf : Measurable F)
    (hs : ∀ (σ : Equiv.Perm (Fin (k+1))) z, F (z ∘ σ) = F z) :
    (∫⁻ p in (rawClockHorizonSlice k T ×ˢ (Set.univ : Set (ℕ→Y))),
      F (fun i => ((rawFiniteMarkedWindow k p).1 i,(rawFiniteMarkedWindow k p).2 i))
       ∂(rawGapTapeLaw r hr).prod (Measure.infinitePi fun _ : ℕ => marks)) =
    poissonPMF ((r*T).toNNReal) (k+1) *
      (∫⁻ z,F z ∂Measure.pi fun _ : Fin (k+1) => (janossyTimeUniform T).prod marks) := by
  symm
  rw [poisson_vs_iid_gap_marked_count_fiber marks k hr hT F hf hs,
    ← rawMarkedHorizonSlice_law marks hr k T]
  have hg : Measurable (fun p : (Fin (k+1)→ℝ) × (Fin (k+1)→Y) => F (fun i => (p.1 i,p.2 i))) :=
    hf.comp (measurable_pi_lambda _ fun i =>
      ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  rw [lintegral_map hg (rawFiniteMarkedWindow_measurable k)]

def rawHorizonSlice (T : ℝ) : ℕ → Set (ℕ→ℝ)
  | 0 => {p | T < p 0}
  | k+1 => rawClockHorizonSlice k T

def cumulativeRawPrefix (p : ℕ→ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, p j

theorem cumulativeRawPrefix_succ (p : ℕ→ℝ) (k : ℕ) :
    cumulativeRawPrefix p (k+1) = cumulativeRawPrefix p k + p k := by
  simp [cumulativeRawPrefix,Finset.sum_range_succ]

theorem rawHorizonSlice_iff {T : ℝ} (hT : 0≤T) (p : ℕ→ℝ) (m : ℕ) :
    p ∈ rawHorizonSlice T m ↔
      cumulativeRawPrefix p m ≤ T ∧ T < cumulativeRawPrefix p (m+1) ∧
        ∀ j<m,0<p j := by
  cases m with
  | zero => simp [rawHorizonSlice,cumulativeRawPrefix,hT]
  | succ k =>
    have H : arrivalCumulative (arrivalPrefix (k+1) p) (Fin.last k) = cumulativeRawPrefix p (k+1) := by
      rw [arrivalCumulative_last]
      exact Fin.sum_univ_eq_sum_range p _
    rw [rawHorizonSlice]
    change ((∀ i : Fin (k+1),0<p i.val) ∧
      arrivalCumulative (arrivalPrefix (k+1) p) (Fin.last k) ≤ T) ∧
      T - arrivalCumulative (arrivalPrefix (k+1) p) (Fin.last k) < p (k+1) ↔ _
    rw [H,cumulativeRawPrefix_succ p (k+1)]
    constructor
    · rintro ⟨⟨hp,h₁⟩,h₂⟩
      exact ⟨h₁,by linarith,fun j hj => hp ⟨j,hj⟩⟩
    · rintro ⟨h₁,h₂,hp⟩
      exact ⟨⟨fun i => hp i.val i.isLt,h₁⟩,by linarith⟩

theorem rawHorizonSlice_measurable (T : ℝ) (k : ℕ) : MeasurableSet (rawHorizonSlice T k) := by
  cases k with
  | zero => exact measurableSet_lt measurable_const (measurable_pi_apply _)
  | succ k => exact rawClockHorizonSlice_measurable k T

theorem rawHorizonSlice_pairwise {T : ℝ} (hT : 0≤T) :
    Pairwise (Disjoint on rawHorizonSlice T) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro p hi hj
  have HI := (rawHorizonSlice_iff hT p i).mp hi
  have HJ := (rawHorizonSlice_iff hT p j).mp hj
  have hh (a b : ℕ) (hab : a ≤ b) (h : ∀ x<b,0<p x) :
      cumulativeRawPrefix p a ≤ cumulativeRawPrefix p b := by
    unfold cumulativeRawPrefix
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
    intro k hk _
    exact (h _ (Finset.mem_range.mp hk)).le
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge ((hh _ _ h HJ.2.2).trans HJ.1)) HI.2.1
  · exact (not_lt_of_ge ((hh _ _ h HI.2.2).trans HI.1)) HJ.2.1

theorem rawHorizonSlice_mass {r T : ℝ} (hr : 0<r) (hT : 0<T) (k : ℕ) :
    (rawGapTapeLaw r hr) (rawHorizonSlice T k) = poissonPMF ((r*T).toNNReal) k := by
  letI := isProbabilityMeasure_expMeasure hr
  cases k with
  | zero =>
    rw [poisson_empty_window_probability hr hT.le,rawHorizonSlice]
    have hE : (rawGapTapeLaw r hr).map (fun p => p 0) = expMeasure r :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure r) 0).map_eq
    rw [← hE,Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi]
    rfl
  | succ k =>
    let ν : Measure Unit := Measure.dirac ()
    haveI : IsProbabilityMeasure ν := inferInstance
    have H := rawMarkedHorizonSlice_matches_PPP ν hr hT k (fun _ => 1) measurable_const
      (fun _ _ => rfl)
    letI := janossyTimeUniform_probability hT
    simpa [rawHorizonSlice,lintegral_const,Measure.restrict_apply_univ,Measure.prod_prod] using H

theorem rawHorizonSlice_exists_ae {r T : ℝ} (hr : 0<r) (hT : 0<T) :
    ∀ᵐ p ∂rawGapTapeLaw r hr, ∃ m,p ∈ rawHorizonSlice T m := by
  let P := rawGapTapeLaw r hr
  haveI : IsProbabilityMeasure P := by
    unfold P rawGapTapeLaw
    letI := isProbabilityMeasure_expMeasure hr
    infer_instance
  have H : P (⋃ m,rawHorizonSlice T m) = 1 := by
    rw [measure_iUnion (rawHorizonSlice_pairwise hT.le) (rawHorizonSlice_measurable T)]
    have HM (m : ℕ) : P (rawHorizonSlice T m) = poissonPMF ((r*T).toNNReal) m := rawHorizonSlice_mass hr hT m
    simp_rw [HM]
    exact (poissonPMF ((r*T).toNNReal)).tsum_coe
  apply ae_iff.mpr
  have E : {p : ℕ→ℝ | ¬∃ m,p ∈ rawHorizonSlice T m} = (⋃ m,rawHorizonSlice T m)ᶜ := by ext p; simp
  rw [E,measure_compl (MeasurableSet.iUnion (rawHorizonSlice_measurable T)) (measure_ne_top _ _),
    measure_univ,H,tsub_self]

def rawHorizonSize (T : ℝ) (p : ℕ→ℝ) : ℕ :=
  if H : ∃ m,p ∈ rawHorizonSlice T m then Nat.find H else 0

theorem rawHorizonSize_of_mem {T : ℝ} (hT : 0≤T) {p : ℕ→ℝ} {m : ℕ}
    (h : p∈rawHorizonSlice T m) : rawHorizonSize T p = m := by
  have H : ∃ j,p∈rawHorizonSlice T j := ⟨m,h⟩
  rw [rawHorizonSize,dif_pos H]
  by_contra hn
  exact Set.disjoint_left.mp (rawHorizonSlice_pairwise hT hn) (Nat.find_spec H) h

def rawHorizonReadout {Y : Type*} (T : ℝ) (p : (ℕ→ℝ) × (ℕ→Y)) :
    PoissonRectangleSample (ℝ×Y) :=
  ⟨rawHorizonSize T p.1, fun i => (arrivalCumulative (arrivalPrefix _ p.1) i,p.2 i.val)⟩

theorem rawHorizonSize_measurable {T : ℝ} (hT : 0≤T) : Measurable (rawHorizonSize T) := by
  apply measurable_to_countable'
  intro k
  have H : rawHorizonSize T ⁻¹' {k} = rawHorizonSlice T k ∪
      if k=0 then (⋃ j, rawHorizonSlice T j)ᶜ else ∅ := by
    ext p
    by_cases Hp : ∃ j,p∈ rawHorizonSlice T j
    · obtain ⟨j,hj⟩ := Hp
      have e := rawHorizonSize_of_mem hT hj
      constructor
      · intro he
        have he' : rawHorizonSize T p = k := he
        exact Or.inl (by rwa [← he',e])
      · rintro (h | h)
        · exact rawHorizonSize_of_mem hT h
        · split at h
          · exact (h (Set.mem_iUnion.mpr ⟨j,hj⟩)).elim
          · exact h.elim
    · have E (j) : p∉ rawHorizonSlice T j := fun hj => Hp ⟨j,hj⟩
      by_cases hk : k=0
      · subst k
        simp [rawHorizonSize,Hp,E]
      · simp [rawHorizonSize,Hp,hk,Ne.symm hk,E,eq_comm]
  rw [H]
  exact (rawHorizonSlice_measurable T k).union (by
    split
    · exact (MeasurableSet.iUnion (rawHorizonSlice_measurable T)).compl
    · exact MeasurableSet.empty)

theorem rawHorizonReadout_measurable {Y : Type*} [MeasurableSpace Y] {T : ℝ}
    (hT : 0≤T) : Measurable (rawHorizonReadout (Y:=Y) T) := by
  let D (m : ℕ) (p : (ℕ→ℝ) × (ℕ→Y)) : PoissonRectangleSample (ℝ×Y) :=
    ⟨m,fun i => (arrivalCumulative (arrivalPrefix m p.1) i,p.2 i.val)⟩
  have hd (m : ℕ) : Measurable (D m) := (poissonRectangleSigma_inclusion_measurable m).comp
    (measurable_pi_lambda _ fun i =>
      ((measurable_pi_apply i).comp (((arrivalCumulative_lebesgue_preserving m).measurable.comp
        (arrivalPrefix_measurable _)).comp measurable_fst)).prodMk ((measurable_pi_apply i.val).comp measurable_snd))
  exact poisson_measurable_finite_choice (rawHorizonSize T ∘ Prod.fst)
    (fun m => (measurableSet_singleton m).preimage ((rawHorizonSize_measurable hT).comp measurable_fst)) D hd

theorem rawHorizonReadout_nonempty {Y : Type*} {T : ℝ} (hT : 0≤T) {k : ℕ}
    {p : (ℕ→ℝ) × (ℕ→Y)} (h : p.1 ∈ rawHorizonSlice T (k+1)) :
    rawHorizonReadout T p = ⟨k+1,fun i => ((rawFiniteMarkedWindow k p).1 i,(rawFiniteMarkedWindow k p).2 i)⟩ := by
  have H := rawHorizonSize_of_mem hT h
  unfold rawHorizonReadout rawFiniteMarkedWindow arrivalPrefix
  generalize rawHorizonSize T p.1 = z at *
  cases H
  rfl

theorem rawHorizonReadout_empty {Y : Type*} {T : ℝ} (hT : 0≤T)
    {p : (ℕ→ℝ) × (ℕ→Y)} (h : p.1 ∈ rawHorizonSlice T 0) :
    rawHorizonReadout T p = ⟨0,Fin.elim0⟩ := by
  have H := rawHorizonSize_of_mem hT h
  unfold rawHorizonReadout
  generalize rawHorizonSize T p.1 = z at *
  cases H
  exact congrArg (Sigma.mk 0) (Subsingleton.elim _ _)

theorem raw_cumulative_horizon_matches_finite_PPP {Y : Type} [MeasurableSpace Y] (marks : Measure Y)
    [IsProbabilityMeasure marks] {r T : ℝ} (hr : 0<r) (hT : 0<T)
    (F : PoissonRectangleSample (ℝ×Y) → ℝ≥0∞) (hF : Measurable F)
    (hs : ∀ m (σ : Equiv.Perm (Fin m)) p, F ⟨m,p ∘ σ⟩ = F ⟨m,p⟩) :
    (∫⁻ p,F (rawHorizonReadout T p)
      ∂(rawGapTapeLaw r hr).prod (Measure.infinitePi fun _ : ℕ => marks)) =
      ∫⁻ p,F p ∂poissonRectangleLaw ((r*T).toNNReal) ((janossyTimeUniform T).prod marks) := by
  let P := (rawGapTapeLaw r hr).prod (Measure.infinitePi fun _ : ℕ => marks)
  let S (m : ℕ) := rawHorizonSlice T m ×ˢ (Set.univ : Set (ℕ→Y))
  letI : IsProbabilityMeasure (rawGapTapeLaw r hr) := by
    unfold rawGapTapeLaw
    letI := isProbabilityMeasure_expMeasure hr
    infer_instance
  letI := janossyTimeUniform_probability hT
  have hsM (m : ℕ) : MeasurableSet (S m) :=
    (rawHorizonSlice_measurable T m).prod MeasurableSet.univ
  have hd : Pairwise (Disjoint on S) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hi hj
    exact Set.disjoint_left.mp (rawHorizonSlice_pairwise hT.le hij) hi.1 hj.1
  have ha : ∀ᵐ p ∂P,p∈ ⋃ m,S m := by
    apply (Measure.ae_prod_iff_ae_ae (MeasurableSet.iUnion hsM)).mpr
    exact (rawHorizonSlice_exists_ae hr hT).mono fun p ⟨m,hm⟩ =>
      ae_of_all _ fun _ => Set.mem_iUnion.mpr ⟨m,hm,Set.mem_univ _⟩
  have hFull : P.restrict (⋃ m,S m) = P := Measure.restrict_eq_self_of_ae_mem ha
  change (∫⁻ p,F (rawHorizonReadout T p) ∂P) = _
  nth_rw 1 [← hFull]
  rw [lintegral_iUnion hsM hd,poissonRectangleLaw,lintegral_sum_measure]
  apply tsum_congr
  intro m
  rw [lintegral_smul_measure,lintegral_map hF (poissonRectangleSigma_inclusion_measurable m)]
  cases m with
  | zero =>
    have H : (∫⁻ p in S 0,F (rawHorizonReadout T p) ∂P) =
      ∫⁻ _ in S 0,F ⟨0,Fin.elim0⟩ ∂P :=
      setLIntegral_congr_fun (hsM 0) (fun p hp => congrArg F (rawHorizonReadout_empty hT.le hp.1))
    rw [H,lintegral_const,Measure.restrict_apply_univ,Measure.prod_prod,measure_univ,mul_one,
      rawHorizonSlice_mass hr hT]
    have HE (p : Fin 0→ℝ×Y) : F ⟨0,p⟩ = F ⟨0,Fin.elim0⟩ :=
      congrArg (fun z : Fin 0→ℝ×Y => F ⟨0,z⟩) (Subsingleton.elim _ _)
    simp_rw [HE,lintegral_const]
    rw [Measure.pi_empty_univ,mul_one,smul_eq_mul,mul_comm]
  | succ k =>
    have H : (∫⁻ p in S (k+1),F (rawHorizonReadout T p) ∂P) =
        ∫⁻ p in S (k+1),F ⟨k+1,fun i => ((rawFiniteMarkedWindow k p).1 i,
          (rawFiniteMarkedWindow k p).2 i)⟩ ∂P :=
      setLIntegral_congr_fun (hsM (k+1)) (fun p hp => congrArg F (rawHorizonReadout_nonempty hT.le hp.1))
    rw [H,smul_eq_mul]
    exact rawMarkedHorizonSlice_matches_PPP marks hr hT k _
      (hF.comp (poissonRectangleSigma_inclusion_measurable _)) (hs _)

#print axioms raw_cumulative_horizon_matches_finite_PPP
#print axioms rawHorizonSlice_exists_ae
#print axioms rawMarkedHorizonSlice_matches_PPP
#print axioms rawClockHorizonSlice_ordered_law
end AABFluid
