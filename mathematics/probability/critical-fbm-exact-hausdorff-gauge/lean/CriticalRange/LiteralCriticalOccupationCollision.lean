import CriticalRange.HLYOriginalLawAllBorelEndBridge

/-! Expose the multiple-preimage null-set conclusion of the exact Hausdorff
occupation theorem on the same probability-one event. The all-Borel
identity gives finite image mass saturation on every fine mesh.
Point separation then puts every multiple image in one Borel null set. -/

open Set Filter Bornology Function MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace CriticalRange
noncomputable section

/-- The all-Borel occupation identity, together with the literal nullity of
the set of points with at least two distinct parameter preimages, for the
original represented isotropic critical fBM. -/
theorem literal_isotropic_critical_fbm_complete_occupation_identity
    {Ω : Type} [MeasurableSpace Ω] {d N : ℕ} (hd : 0<d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H : ℝ) (hH0 : 0<H) (hH1 : H<1)
    (hcrit : H*(d:ℝ)=(N:ℝ)) (law : IsLiteralIsotropicFBMFiniteLaw P x H) :
    ∃ c : ℝ≥0∞, 0<c ∧ c≠∞ ∧ ∀ᵐ ω ∂P,
      (∀ (A : Set (ParameterEuclidean N)) (E : Set (CriticalSpatial d)),
        MeasurableSet A → MeasurableSet E →
        NullMeasurableSet (((fun t => x (ω,t)) '' A) ∩ E) (criticalDiameterMeasure d) ∧
        criticalDiameterMeasure d (((fun t => x (ω,t)) '' A) ∩ E) =
          c * (volume : Measure (ParameterEuclidean N)) (A ∩ (fun t => x (ω,t)) ⁻¹' E)) ∧
      ∃ D : Set (CriticalSpatial d), MeasurableSet D ∧ criticalDiameterMeasure d D = 0 ∧
        {z | ∃ u v : ParameterEuclidean N, u ≠ v ∧ x (ω,u) = z ∧ x (ω,v) = z} ⊆ D := by
  classical
  obtain ⟨c,hc,hcTop,hAll⟩ :=
    HLYOriginalAllBorelBridge.literal_isotropic_critical_fbm_occupation_identity_from_original_cover
      hd P x hx hcx H hH0 hH1 hcrit law
  refine ⟨c,hc,hcTop,?_⟩
  filter_upwards [hcx,hAll] with ω hf hAll
  refine ⟨hAll,?_⟩
  let f (t : ParameterEuclidean N) := x (ω,t)
  let η : Measure (CriticalSpatial d) := criticalDiameterMeasure d
  let μ : Measure (ParameterEuclidean N) := volume
  let J := literalCriticalExhaustionCube N
  let U (r n : ℕ) := literalCriticalExhaustionMesh N r n
  have hJc (r : ℕ) : IsCompact (J r) := isCompact_literal_critical_affine_cube N _ _
  have hUc (r n : ℕ) (i : Fin N → Fin (n+1)) : IsCompact (U r n i) :=
    isCompact_literal_critical_affine_cube N _ _
  have hηU (r n : ℕ) (i : Fin N → Fin (n+1)) : MeasurableSet (f '' U r n i) :=
    ((hUc r n i).image hf).isClosed.measurableSet
  have hMass (A : Set (ParameterEuclidean N)) (hA : MeasurableSet A) :
      η (f '' A) = c * μ A := by
    have h := (hAll A univ hA MeasurableSet.univ).2
    simpa only [inter_univ,preimage_univ] using h
  have hC (r : ℕ) : η (f '' J r) = c*μ (J r) :=
    hMass _ (hJc r).isClosed.measurableSet
  have hCells (r n : ℕ) (i : Fin N → Fin (n+1)) : η (f '' U r n i) = c*μ (U r n i) :=
    hMass _ (hUc r n i).isClosed.measurableSet
  have hμFin (r : ℕ) : μ (J r) ≠ ∞ := (hJc r).measure_lt_top.ne
  have hηFin (r : ℕ) : η (f '' J r) ≠ ∞ := by
    rw [hC]
    exact ENNReal.mul_ne_top hcTop (hμFin r)
  have hCover (r n : ℕ) : (⋃ i, U r n i) = J r := literal_critical_exhaustion_mesh_cover N r n
  have hImageCover (r n : ℕ) : (⋃ i, f '' U r n i) = f '' J r := by
    rw [← image_iUnion,hCover]
  have hμSum (r n : ℕ) : (∑ i, μ (U r n i)) = μ (J r) :=
    literal_critical_exhaustion_mesh_volume_sum N r n
  have hηOverlap (r n : ℕ) : Pairwise (AEDisjoint η on (fun i : Fin N → Fin (n+1) => f '' U r n i)) := by
    intro i j hij
    have hFin : η (⋃ l, f '' U r n l) ≠ ∞ := by rw [hImageCover]; exact hηFin r
    have hSum : η (⋃ l, f '' U r n l) = ∑ l, η (f '' U r n l) := by
      rw [hImageCover,hC]
      simp only [hCells,← Finset.mul_sum,hμSum]
    exact actual_measure_inter_eq_zero_of_finite_union_saturation η (fun l => f '' U r n l)
      (hηU r n) hFin hSum i j hij
  let defect (r n : ℕ) (i j : Fin N → Fin (n+1)) : Set (CriticalSpatial d) :=
    if i = j then ∅ else (f '' U r n i) ∩ (f '' U r n j)
  let D : Set (CriticalSpatial d) := ⋃ r, ⋃ n, ⋃ i, ⋃ j, defect r n i j
  have hD : MeasurableSet D := by
    refine MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun n =>
      MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
    by_cases h : i=j
    · simp only [defect,if_pos h,MeasurableSet.empty]
    · simp only [defect,if_neg h]
      exact (hηU r n i).inter (hηU r n j)
  have hD₀ : η D = 0 := by
    refine measure_iUnion_null fun r => measure_iUnion_null fun n =>
      measure_iUnion_null fun i => measure_iUnion_null fun j => ?_
    by_cases h : i=j
    · simp only [defect,if_pos h,measure_empty]
    · simp only [defect,if_neg h]
      exact hηOverlap r n h
  have hJmono : Monotone J := literal_critical_exhaustion_cube_monotone N
  have hJcover : (⋃ r, J r) = univ := literal_critical_exhaustion_cube_union N
  have hSep (u v : ParameterEuclidean N) (huv : u≠v) (he : f u=f v) : f u ∈ D := by
    have hu : u ∈ ⋃ r, J r := hJcover.symm ▸ mem_univ u
    have hv : v ∈ ⋃ r, J r := hJcover.symm ▸ mem_univ v
    obtain ⟨r₁,hr₁⟩ := mem_iUnion.mp hu
    obtain ⟨r₂,hr₂⟩ := mem_iUnion.mp hv
    let r := max r₁ r₂
    have hu' : u ∈ J r := hJmono (le_max_left _ _) hr₁
    have hv' : v ∈ J r := hJmono (le_max_right _ _) hr₂
    have hDist : 0<dist v u := dist_pos.mpr huv.symm
    have huBall : u ∈ Metric.ball u (dist v u) := Metric.mem_ball_self hDist
    obtain ⟨n,hn⟩ := literal_critical_exhaustion_mesh_fine N r u _ Metric.isOpen_ball huBall
    have hUi : u ∈ ⋃ i, U r n i := (hCover r n).symm ▸ hu'
    have hUj : v ∈ ⋃ j, U r n j := (hCover r n).symm ▸ hv'
    obtain ⟨i,hi⟩ := mem_iUnion.mp hUi
    obtain ⟨j,hj⟩ := mem_iUnion.mp hUj
    have hij : i≠j := by
      intro h
      subst j
      have hvBall : v ∈ Metric.ball u (dist v u) := hn n le_rfl i hi hj
      exact (lt_irrefl (dist v u)) hvBall
    refine mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,?_⟩⟩⟩⟩
    simp only [defect,if_neg hij]
    exact ⟨⟨u,hi,rfl⟩,⟨v,hj,he.symm⟩⟩
  refine ⟨D,hD,hD₀,?_⟩
  rintro z ⟨u,v,huv,hu,hv⟩
  have he : f u=f v := hu.trans hv.symm
  rw [← hu]
  exact hSep u v huv he

/-- A set with multiple preimages is contained in a Borel null set, hence
it is null for the literal diameter Hausdorff measure. -/
theorem literal_isotropic_critical_fbm_multiple_preimage_null
    {Ω : Type} [MeasurableSpace Ω] {d N : ℕ} (hd : 0<d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H : ℝ) (hH0 : 0<H) (hH1 : H<1)
    (hcrit : H*(d:ℝ)=(N:ℝ)) (law : IsLiteralIsotropicFBMFiniteLaw P x H) :
    ∀ᵐ ω ∂P, criticalDiameterMeasure d
      {z | ∃ u v : ParameterEuclidean N, u ≠ v ∧ x (ω,u) = z ∧ x (ω,v) = z} = 0 := by
  obtain ⟨c,hc,hcTop,hAll⟩ :=
    literal_isotropic_critical_fbm_complete_occupation_identity hd P x hx hcx H hH0 hH1 hcrit law
  filter_upwards [hAll] with ω hω
  obtain ⟨D,hD,hD₀,hSub⟩ := hω.2
  exact measure_mono_null hSub hD₀

end

#print axioms literal_isotropic_critical_fbm_complete_occupation_identity
#print axioms literal_isotropic_critical_fbm_multiple_preimage_null

end CriticalRange
