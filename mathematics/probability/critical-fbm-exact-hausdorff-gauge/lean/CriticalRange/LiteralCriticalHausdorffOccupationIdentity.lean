import CriticalRange.LiteralCriticalExhaustionMesh
import CriticalRange.LiteralOccupationFromFineMesh
import CriticalRange.LiteralOccupationLocalToGlobal

/-! Literal all-Borel critical range occupation formula for the
original isotropic critical fBM. A single countable common event
covers the expanding compact cubes and every fine mesh cell.
True parameter and image measure saturation gives null overlaps;
point separation yields a Borel null defect, not global injectivity.
The deterministic local comparison and Lusin–Souslin transport then
apply pathwise to every Borel pair on this same event. -/

open Set Filter Bornology Function MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace CriticalRange
noncomputable section

private abbrev CriticalOccupationCubeCode (N : ℕ) :=
  ℕ ⊕ (ℕ × (Σ n : ℕ, (Fin N → Fin (n+1))))

private def criticalOccupationCubeScale {N : ℕ} (i : CriticalOccupationCubeCode N) : ℝ :=
  match i with
  | Sum.inl r => literalCriticalExhaustionLength r
  | Sum.inr (r,⟨n,j⟩) => literalCriticalExhaustionMeshScale r n

private def criticalOccupationCubeAnchor {N : ℕ} (i : CriticalOccupationCubeCode N) :
    ParameterEuclidean N :=
  match i with
  | Sum.inl r => literalCriticalExhaustionAnchor N r
  | Sum.inr (r,⟨n,j⟩) => literalCriticalExhaustionMeshAnchor r n j

private theorem critical_occupation_cube_scale_pos {N : ℕ} (i : CriticalOccupationCubeCode N) :
    0<criticalOccupationCubeScale i := by
  rcases i with r|⟨r,n,j⟩
  · exact literal_critical_exhaustion_length_pos r
  · exact literal_critical_exhaustion_mesh_scale_pos r n

/-- For the actual original critical isotropic fBM and the literal
diameter gauge, there is a deterministic positive finite constant
and one probability-one event for every Borel parameter set and
every Borel target set. The image intersection is measurable after
Hausdorff completion, without an injectivity assertion. The only
stochastic external premises are the named Pitt SLND, centered
Hardy–Littlewood weak (1,1), and HLY gamma-zero upper cover bound. -/
theorem literal_isotropic_critical_fbm_hausdorff_occupation_identity
    {Ω : Type} [MeasurableSpace Ω] {d N : ℕ} (hd : 0<d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H σ : ℝ) (hH0 : 0<H) (hH1 : H<1) (hσ : 0<σ)
    (hcrit : H*(d:ℝ)=(N:ℝ)) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (hpitt : PittFiniteScalarSLND (ParameterEuclidean N) H σ)
    (W : ℝ≥0∞) (hW : 1≤W) (hWTop : W≠∞)
    (hweak : ClassicalCenteredHardyLittlewoodWeakOneOne d W)
    (hUpper : HLYGammaZeroExternalCoverBound P x (literalCriticalUnitCube N)) :
    ∃ c : ℝ≥0∞, 0<c ∧ c≠∞ ∧ ∀ᵐ ω ∂P,
      ∀ (A : Set (ParameterEuclidean N)) (E : Set (CriticalSpatial d)),
        MeasurableSet A → MeasurableSet E →
        NullMeasurableSet (((fun t => x (ω,t)) '' A) ∩ E) (criticalDiameterMeasure d) ∧
        criticalDiameterMeasure d (((fun t => x (ω,t)) '' A) ∩ E) =
          c * (volume : Measure (ParameterEuclidean N)) (A ∩ (fun t => x (ω,t)) ⁻¹' E) := by
  classical
  obtain ⟨c,hc,hcTop,hAll⟩ := literal_critical_positive_deterministic_affine_cube_masses
    (ι:=CriticalOccupationCubeCode N) hd P x hx hcx H σ hH0 hH1 hσ hcrit law hpitt W hW
    hWTop hweak hUpper criticalOccupationCubeScale critical_occupation_cube_scale_pos
    criticalOccupationCubeAnchor
  refine ⟨c,hc,hcTop,?_⟩
  filter_upwards [hcx,hAll] with ω hf hMass
  let f (t : ParameterEuclidean N) := x (ω,t)
  let η : Measure (CriticalSpatial d) := criticalDiameterMeasure d
  let μ : Measure (ParameterEuclidean N) := volume
  let J := literalCriticalExhaustionCube N
  let U (r n : ℕ) := literalCriticalExhaustionMesh N r n
  have hJc (r : ℕ) : IsCompact (J r) := isCompact_literal_critical_affine_cube N _ _
  have hUc (r n : ℕ) (i : Fin N → Fin (n+1)) : IsCompact (U r n i) :=
    isCompact_literal_critical_affine_cube N _ _
  have hJ (r : ℕ) : MeasurableSet (J r) := (hJc r).isClosed.measurableSet
  have hU (r n : ℕ) (i : Fin N → Fin (n+1)) : MeasurableSet (U r n i) :=
    (hUc r n i).isClosed.measurableSet
  have hηU (r n : ℕ) (i : Fin N → Fin (n+1)) : MeasurableSet (f '' U r n i) :=
    ((hUc r n i).image hf).isClosed.measurableSet
  have hC (r : ℕ) : η (f '' J r) = c*μ (J r) := by
    have h := hMass (Sum.inl r)
    change η (f '' J r) = ENNReal.ofReal ((literalCriticalExhaustionLength r)^N) * c at h
    change η (f '' J r) = c*volume (literalAffineParameterCell
      (literalCriticalExhaustionLength r) (literalCriticalExhaustionAnchor N r)
      (literalCriticalUnitCube N))
    rw [volume_literal_critical_affine_cube N (literal_critical_exhaustion_length_pos r).le,mul_comm c]
    exact h
  have hCells (r n : ℕ) (i : Fin N → Fin (n+1)) : η (f '' U r n i) = c*μ (U r n i) := by
    have h := hMass (Sum.inr (r,⟨n,i⟩))
    change η (f '' U r n i) = ENNReal.ofReal ((literalCriticalExhaustionMeshScale r n)^N) * c at h
    change η (f '' U r n i) = c*volume (literalAffineParameterCell
      (literalCriticalExhaustionMeshScale r n) (literalCriticalExhaustionMeshAnchor r n i)
      (literalCriticalUnitCube N))
    rw [volume_literal_critical_affine_cube N (literal_critical_exhaustion_mesh_scale_pos r n).le,
      mul_comm c]
    exact h
  have hμFin (r : ℕ) : μ (J r) ≠ ∞ := (hJc r).measure_lt_top.ne
  have hηFin (r : ℕ) : η (f '' J r) ≠ ∞ := by
    rw [hC]
    exact ENNReal.mul_ne_top hcTop (hμFin r)
  have hCover (r n : ℕ) : (⋃ i, U r n i) = J r := literal_critical_exhaustion_mesh_cover N r n
  have hImageCover (r n : ℕ) : (⋃ i, f '' U r n i) = f '' J r := by
    rw [← image_iUnion,hCover]
  have hμSum (r n : ℕ) : (∑ i, μ (U r n i)) = μ (J r) :=
    literal_critical_exhaustion_mesh_volume_sum N r n
  have hμOverlap (r n : ℕ) : Pairwise (AEDisjoint μ on U r n) := by
    intro i j hij
    have hFin : μ (⋃ l, U r n l) ≠ ∞ := by rw [hCover]; exact hμFin r
    have hSum : μ (⋃ l, U r n l) = ∑ l, μ (U r n l) := by
      rw [hCover,hμSum]
    exact actual_measure_inter_eq_zero_of_finite_union_saturation μ (U r n) (hU r n)
      hFin hSum i j hij
  have hηOverlap (r n : ℕ) : Pairwise (AEDisjoint η on (fun i : Fin N → Fin (n+1) => f '' U r n i)) := by
    intro i j hij
    have hFin : η (⋃ l, f '' U r n l) ≠ ∞ := by rw [hImageCover]; exact hηFin r
    have hSum : η (⋃ l, f '' U r n l) = ∑ l, η (f '' U r n l) := by
      rw [hImageCover,hC]
      simp only [hCells,← Finset.mul_sum,hμSum]
    exact actual_measure_inter_eq_zero_of_finite_union_saturation η (fun l => f '' U r n l)
      (hηU r n) hFin hSum i j hij
  have hLoc (r : ℕ) : η.restrict (f '' J r) = c • Measure.map f (μ.restrict (J r)) :=
    occupation_local_measure_of_ae_disjoint_fine_mesh μ η f hf (J r) (hJc r)
      (fun n => Fin N → Fin (n+1)) (U r) (hUc r) (hCover r)
      (fun t _ V hV htV => literal_critical_exhaustion_mesh_fine N r t V hV htV)
      (hμOverlap r) (hηOverlap r) c (hCells r) (hηFin r)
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
  have hInj : InjOn f (f ⁻¹' Dᶜ) := by
    intro u hu v _ h
    by_contra hne
    exact hu (hSep u v hne h)
  exact occupation_identity_of_local_images_and_defect μ η f hf J hJ hJmono hJcover
    c hc.ne' hLoc D hD hD₀ hInj

end
end CriticalRange
