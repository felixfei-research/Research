import RobinPlanarGroundSign
noncomputable section
open Set Metric Filter MeasureTheory
open scoped NNReal ENNReal InnerProductSpace Topology ContDiff
namespace RobinFull
open SemidiskPhysical EndoConnected
set_option maxHeartbeats 2500000
variable {dim : ℕ} [Nontrivial (Point dim)]
def LocalInteriorEigen (K : CenteredRegion dim) (lam : ℝ) (u : H1 K.region) : Prop :=
  ∀ (φ : Point dim→ℝ) (hφ : ContDiff ℝ 1 φ),HasCompactSupport φ→tsupport φ⊆K.region.carrier→
    (∑ i : Fin dim,⟪partialMap K.region.carrier i u.val,partialMap K.region.carrier i (H1SmoothValue K.region φ hφ).val⟫_ℝ)=
      lam*⟪H1Mass K.region u,H1Mass K.region (H1SmoothValue K.region φ hφ)⟫_ℝ

theorem interior_weak_helmholtz_local (K : CenteredRegion dim) {lam : ℝ} {u : H1 K.region}
    (hu : LocalInteriorEigen K lam u) {φ : Point dim→ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hC : HasCompactSupport φ) (hD : tsupport φ⊆K.region.carrier) :
    (∑ i : Fin dim, ∫ z in K.region.carrier, bulkPartial i (bulkPartial i φ) z * H1Mass K.region u z)
      = -lam * ∫ z in K.region.carrier,φ z * H1Mass K.region u z := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  let w := H1SmoothValue K.region φ hφ1
  have H := hu φ hφ1 hC hD
  change (∑ i : Fin dim,⟪partialMap K.region.carrier i u.val,partialMap K.region.carrier i w.val⟫_ℝ)=_ at H
  have hg (i : Fin dim) : ⟪partialMap K.region.carrier i u.val,partialMap K.region.carrier i w.val⟫_ℝ =
      -(∫ z in K.region.carrier,bulkPartial i (bulkPartial i φ) z * H1Mass K.region u z) := by
    have h1 : ContDiff ℝ 1 (bulkPartial i φ) := (partial_smooth_inf hφ i).of_le (by norm_num)
    have W := graph_weak K.region u i (bulkPartial i φ) h1
      (hC.fderiv_apply ℝ (EuclideanSpace.single i (1:ℝ))) ((partial_support i).trans hD)
    rw [bulk_pair_integral,bulk_pair_integral] at W
    rw [MeasureTheory.L2.inner_def]
    apply Eq.trans _ W
    apply integral_congr_ae
    filter_upwards [H1_smooth_partial_ae K.region φ hφ1 i] with z hz
    change partialMap K.region.carrier i w.val z=bulkPartial i φ z at hz
    simp [hz,mul_comm]
  have hm : ⟪H1Mass K.region u,H1Mass K.region w⟫_ℝ =
      ∫ z in K.region.carrier,φ z*H1Mass K.region u z := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [H1_smooth_mass_ae K.region φ hφ1] with z hz
    change H1Mass K.region w z=φ z at hz
    simp [hz,mul_comm]
  simp_rw [hg] at H
  rw [hm,Finset.sum_neg_distrib] at H
  linarith
theorem bulk_weak_helmholtz_lap_local (K : CenteredRegion 2) {lam : ℝ} {u : H1 K.region}
    (hu : LocalInteriorEigen K lam u) {φ : Point 2→ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hC : HasCompactSupport φ) (hD : tsupport φ⊆K.region.carrier) :
    (∫ z in K.region.carrier,bulkLap φ z * H1Mass K.region u z) =
      -lam*(∫ z in K.region.carrier,φ z * H1Mass K.region u z) := by
  unfold bulkLap
  simp_rw [Finset.sum_mul]
  rw [integral_finset_sum]
  · exact interior_weak_helmholtz_local K hu hφ hC hD
  · intro i hi
    have H : Continuous (bulkPartial i (bulkPartial i φ)) :=
      (partial_smooth_inf (partial_smooth_inf hφ i) i).continuous
    exact (cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet H).integrable_mul (q:=2)
      (Lp.memLp (H1Mass K.region u))


theorem planar_weak_helmholtz_local (K : CenteredRegion 2) {lam : ℝ} {u : H1 K.region}
    (hu : LocalInteriorEigen K lam u) {φ : (ℝ×ℝ)→ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hC : HasCompactSupport φ) (hD : tsupport φ⊆planarRegion K.region) :
    (∫ z,SemidiskPhysical.planarLaplacian φ z*planarZeroMass K.region u z) =
      -lam * ∫ z,φ z*planarZeroMass K.region u z := by
  let ψ := φ ∘ robinPlaneCLE
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp robinPlaneCLE.contDiff
  have hψC : HasCompactSupport ψ := hC.comp_homeomorph robinPlaneCLE.toHomeomorph
  have hψD : tsupport ψ⊆K.region.carrier := by
    -- Use exact image support rather than closure in open set.
    rw [show tsupport ψ = robinPlaneCLE ⁻¹' tsupport φ by
      change closure (robinPlaneCLE.toHomeomorph ⁻¹' Function.support φ)=robinPlaneCLE.toHomeomorph ⁻¹' closure (Function.support φ)
      rw [robinPlaneCLE.toHomeomorph.preimage_closure]]
    intro z hz
    have H := hD hz
    change robinPlaneCLE.symm (robinPlaneCLE z)∈K.region.carrier at H
    rwa [ContinuousLinearEquiv.symm_apply_apply] at H
  have H := bulk_weak_helmholtz_lap_local K hu hψ hψC hψD
  have h1 : (∫ z,SemidiskPhysical.planarLaplacian φ z*planarZeroMass K.region u z) =
      ∫ z in K.region.carrier,bulkLap ψ z*H1Mass K.region u z := by
    rw [←robin_plane_volumePreserving.integral_comp SharpSteklov.euclideanCoordinates.measurableEmbedding]
    rw [←integral_indicator K.region.open_carrier.measurableSet]
    apply integral_congr_ae
    filter_upwards with z
    unfold planarZeroMass
    rw [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply]
    by_cases hz : z∈K.region.carrier
    · rw [indicator_of_mem hz,indicator_of_mem hz,robin_plane_lap hφ]
    · rw [indicator_of_notMem hz,indicator_of_notMem hz,mul_zero]
  have h2 : (∫ z,φ z*planarZeroMass K.region u z) =
      ∫ z in K.region.carrier,ψ z*H1Mass K.region u z := by
    rw [←robin_plane_volumePreserving.integral_comp SharpSteklov.euclideanCoordinates.measurableEmbedding]
    rw [←integral_indicator K.region.open_carrier.measurableSet]
    apply integral_congr_ae
    filter_upwards with z
    unfold planarZeroMass ψ
    rw [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply]
    by_cases hz : z∈K.region.carrier
    · rw [indicator_of_mem hz,indicator_of_mem hz]
      rfl
    · rw [indicator_of_notMem hz,indicator_of_notMem hz,mul_zero]
  rw [h1,h2,H]

#print axioms interior_weak_helmholtz_local
#print axioms bulk_weak_helmholtz_lap_local
#print axioms planar_weak_helmholtz_local
end RobinFull
