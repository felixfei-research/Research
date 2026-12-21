import SteklovActualCollarWeakTrace
import SteklovCellTraceAdmissible

/-!
Actual clamped collar in its physical rotated frame. On the open
collar its physical gradient is exactly the already verified triangular
push with vertical factor one. The unmeasured artificial bottom has
zero trace. Thus flat one-sided strict negativity transports with a
small physical shear to literal Euclidean volume and physical top
Hausdorff arclength, before whole-body/disjoint-collar assembly.
-/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal ENNReal

namespace SharpSteklov

def actualUnrotatedCollarProbe (l r h : ℝ) (c : ℝ → ℝ) (u : PlanarTest) (z : Plane) : ℝ :=
  let p := collarReferencePoint l r h c z
  u p.1 p.2

def actualCollarInterior (l r h : ℝ) (c : ℝ → ℝ) : Set Plane :=
  {z | euclideanX z ∈ Ioo l r ∧ euclideanY z-c (euclideanX z) ∈ Ioo (-h) h}

def actualCollarTop (l r h : ℝ) (c : ℝ → ℝ) : Set Plane :=
  euclideanGraph (fun x => c x+h) '' Icc l r

theorem actualCollarInterior_isOpen {l r h : ℝ} {c : ℝ → ℝ} (hc : Continuous c) :
    IsOpen (actualCollarInterior l r h c) := by
  exact (isOpen_Ioo.preimage euclideanX_lipschitz.continuous).inter
    (isOpen_Ioo.preimage (euclideanY_lipschitz.continuous.sub (hc.comp euclideanX_lipschitz.continuous)))

private theorem actualCollarInterior_shape (l r h : ℝ) (c : ℝ → ℝ) (p : ℝ × ℝ) :
    euclideanCoordinates.symm p ∈ actualCollarInterior l r h c ↔
      p.1 ∈ Ioo l r ∧ p.2 ∈ Ioo ((fun _ : ℝ => (1:ℝ)) p.1*(-h)+c p.1)
        ((fun _ : ℝ => (1:ℝ)) p.1*h+c p.1) := by
  unfold actualCollarInterior
  simp only [Set.mem_setOf_eq,← euclideanCoordinates_fst,← euclideanCoordinates_snd,
    MeasurableEquiv.apply_symm_apply,one_mul]
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨hx,by exact ⟨by linarith [hy.1],by linarith [hy.2]⟩⟩
  · rintro ⟨hx,hy⟩
    exact ⟨hx,by exact ⟨by linarith [hy.1],by linarith [hy.2]⟩⟩

private theorem clamped_eq_raw_on_reference_slice {l r h : ℝ} {c : ℝ → ℝ} {u : PlanarTest}
    {z : Plane} (hx : euclideanX z ∈ Icc l r)
    (hy : euclideanY z-c (euclideanX z) ∈ Icc (-h) h) :
    actualUnrotatedCollarProbe l r h c u z =
      euclideanTrial (physicalCellPush l r (fun _ => 1) c u) z := by
  unfold actualUnrotatedCollarProbe collarReferencePoint euclideanTrial
  simp only [collarClamp_eq_of_mem hx,collarClamp_eq_of_mem hy]
  change u (euclideanX z) (euclideanY z-c (euclideanX z)) =
    cutExtend l r (affineVerticalTest (fun _ => 1) c u) (euclideanX z,euclideanY z)
  rw [cutExtend_inside _ hx]
  simp [affineVerticalTest]

private theorem clamped_eq_raw_actual_local_bulk {l r h : ℝ} {c : ℝ → ℝ} {u : PlanarTest}
    (hc : Continuous c) :
    actualEuclideanWeakEnergy (actualCollarInterior l r h c) (actualUnrotatedCollarProbe l r h c u) =
      actualEuclideanWeakEnergy (actualCollarInterior l r h c)
        (euclideanTrial (physicalCellPush l r (fun _ => 1) c u)) := by
  have hO := actualCollarInterior_isOpen (l := l) (r := r) (h := h) hc
  unfold actualEuclideanWeakEnergy
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
  have hLoc : actualUnrotatedCollarProbe l r h c u =ᶠ[𝓝 z]
      euclideanTrial (physicalCellPush l r (fun _ => 1) c u) := by
    have hNear : ∀ᶠ w in 𝓝 z, w ∈ actualCollarInterior l r h c := hO.mem_nhds hz
    filter_upwards [hNear] with w hw
    exact clamped_eq_raw_on_reference_slice (Ioo_subset_Icc_self hw.1) (Ioo_subset_Icc_self hw.2)
  simp only [hLoc.lineDeriv_eq]

private theorem real_affine_collar_bottom_zero {l r h : ℝ} {c : ℝ → ℝ} {u : PlanarTest}
    (hc : Continuous c) (hBottom : ∀ x, u x (-h)=0) :
    realCellSideTrace l r (-h) (fun _ => 1) c (physicalCellPush l r (fun _ => 1) c u) = 0 := by
  unfold realCellSideTrace
  simp only [one_mul]
  have hS : IsCompact (euclideanGraph (fun x => c x+(-h)) '' Icc l r) :=
    isCompact_Icc.image_of_continuousOn (euclideanGraph_continuousOn
      ((hc.add continuous_const).continuousOn))
  calc
    _ = ∫ z in euclideanGraph (fun x => c x+(-h)) '' Icc l r, (0:ℝ)
          ∂Measure.hausdorffMeasure 1 := by
      apply setIntegral_congr_fun hS.measurableSet
      rintro _ ⟨x,hx,rfl⟩
      simp only [euclideanX_euclideanGraph,euclideanY_euclideanGraph]
      rw [show c x+(-h)=c x+(fun _ : ℝ => (1:ℝ)) x*(-h) by ring,
        physicalCellPush_trace_eq _ _ _ hx (by norm_num : (1:ℝ) ≠ 0),hBottom x]
      simp
    _ = _ := by simp

private theorem clamped_eq_raw_actual_top_trace {l r h : ℝ} {c : ℝ → ℝ} {u : PlanarTest}
    (hh : 0 ≤ h) (hc : Continuous c) :
    (∫ z in actualCollarTop l r h c, (actualUnrotatedCollarProbe l r h c u z)^2
      ∂Measure.hausdorffMeasure 1) =
    realCellSideTrace l r h (fun _ => 1) c (physicalCellPush l r (fun _ => 1) c u) := by
  unfold actualCollarTop realCellSideTrace
  simp only [one_mul]
  have hS : IsCompact (euclideanGraph (fun x => c x+h) '' Icc l r) :=
    isCompact_Icc.image_of_continuousOn (euclideanGraph_continuousOn
      ((hc.add continuous_const).continuousOn))
  apply setIntegral_congr_fun hS.measurableSet
  rintro _ ⟨x,hx,rfl⟩
  have hX : euclideanX (euclideanGraph (fun x => c x+h) x) ∈ Icc l r := by
    simpa only [euclideanX_euclideanGraph] using hx
  have hY : euclideanY (euclideanGraph (fun x => c x+h) x)-
      c (euclideanX (euclideanGraph (fun x => c x+h) x)) ∈ Icc (-h) h := by
    simp only [euclideanX_euclideanGraph,euclideanY_euclideanGraph]
    rw [show c x+h-c x=h by ring]
    exact ⟨neg_le_self hh,le_rfl⟩
  exact congrArg (fun v : ℝ => v^2) (clamped_eq_raw_on_reference_slice hX hY)

theorem actual_clamped_collar_top_form_strict_negative
    {l r h η t : ℝ} (hlr : l ≤ r) (hh : 0 < h) (hη : 0 ≤ η) (hη' : η ≤ 1/2)
    (ht : 0 < t) {C : Set Plane} (hC : IsCompact C)
    {c : ℝ → ℝ} (hc : LipschitzWith η.toNNReal c) (hFit : actualCollarInterior l r h c ⊆ C)
    {u : PlanarTest} (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ => u p.1 p.2))
    (hEnds : ∀ y, u l y=0 ∧ u r y=0) (hBottom : ∀ x, u x (-h)=0)
    (hNeg : flatCellBulk l r h u - (t/(1+4*η))*flatCellBoundaryTrace l r h u < 0) :
    actualEuclideanWeakEnergy (actualCollarInterior l r h c) (actualUnrotatedCollarProbe l r h c u) -
      t*(∫ z in actualCollarTop l r h c, (actualUnrotatedCollarProbe l r h c u z)^2
        ∂Measure.hausdorffMeasure 1) < 0 := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.image hc.continuous : IsCompact (c '' Icc l r)).isBounded.exists_norm_le
  obtain ⟨P,hP⟩ := (hC.image euclideanY_lipschitz.continuous).isBounded.exists_norm_le
  let M' : ℝ≥0 := ⟨max M 0,le_max_right M 0⟩
  let P' : ℝ≥0 := ⟨max P 0,le_max_right P 0⟩
  have hNear : ∀ᵐ x ∂volume.restrict (Icc l r),
      1-η ≤ (fun _ : ℝ => (1:ℝ)) x ∧ (fun _ : ℝ => (1:ℝ)) x ≤ 1+η ∧
      ∀ y ∈ Icc (-h) h, |deriv c x+deriv (fun _ : ℝ => (1:ℝ)) x*y| ≤ η := by
    exact Filter.Eventually.of_forall fun x => ⟨by dsimp; linarith,by dsimp; linarith,fun y _ => by
      rw [deriv_const,zero_mul,add_zero,← Real.norm_eq_abs]
      simpa only [Real.coe_toNNReal _ hη] using norm_deriv_le_of_lipschitz (x₀ := x) hc⟩
  have ha : LipschitzOnWith 0 (fun _ : ℝ => (1:ℝ)) (Icc l r) :=
    (LipschitzWith.const _).lipschitzOnWith
  obtain ⟨_,_,hLocal⟩ := actual_euclidean_transported_cell_negative hC
    (actualCollarInterior_isOpen hc.continuous) hFit (ε := 1) (B := M') (Z := P')
    hlr hh hη hη' ht (by norm_num) ha hc.lipschitzOnWith (fun _ _ => by norm_num)
    (fun x hx => by
      rw [← Real.norm_eq_abs]
      exact (hM _ (mem_image_of_mem c hx)).trans (le_max_left M 0))
    (fun z hz => by
      rw [← Real.norm_eq_abs]
      exact (hP _ (mem_image_of_mem euclideanY hz)).trans (le_max_left P 0))
    (actualCollarInterior_shape l r h c) hu hEnds hNear hNeg
  rw [clamped_eq_raw_actual_local_bulk hc.continuous,clamped_eq_raw_actual_top_trace hh.le hc.continuous]
  simpa only [realCellBoundaryTrace,real_affine_collar_bottom_zero hc.continuous hBottom,add_zero] using hLocal

#print axioms actual_clamped_collar_top_form_strict_negative
end SharpSteklov
