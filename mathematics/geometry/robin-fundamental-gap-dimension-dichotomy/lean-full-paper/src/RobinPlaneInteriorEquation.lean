import RobinPlaneChart
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology ContDiff
namespace RobinFull
set_option maxHeartbeats 1600000

abbrev planarRegion (K : Region 2) := robinPlaneCLE.symm ⁻¹' K.carrier
def planarZeroMass (K : Region 2) (u : H1 K) : (ℝ×ℝ)→ℝ :=
  K.carrier.indicator (fun z=>H1Mass K u z) ∘ robinPlaneCLE.symm

theorem planar_region_open (K : Region 2) : IsOpen (planarRegion K) :=
  K.open_carrier.preimage robinPlaneCLE.symm.continuous

theorem planar_zero_memLp (K : Region 2) (u : H1 K) :
    MemLp (planarZeroMass K u) 2 volume := by
  have H := (memLp_indicator_iff_restrict K.open_carrier.measurableSet).2 (Lp.memLp (H1Mass K u))
  exact H.comp_measurePreserving (SharpSteklov.euclideanCoordinates_volumePreserving.symm SharpSteklov.euclideanCoordinates)

theorem planar_zero_nonneg (K : Region 2) (u : H1 K)
    (hu : ∀ᵐ z ∂BulkMeasure K.carrier,0≤H1Mass K u z) :
    ∀ᵐ z ∂volume,0≤planarZeroMass K u z := by
  have H := (ae_restrict_iff' K.open_carrier.measurableSet).mp hu
  have H' : ∀ᵐ z : Point 2 ∂volume,0≤K.carrier.indicator (fun x=>H1Mass K u x) z := by
    filter_upwards [H] with z hz
    by_cases h : z∈K.carrier
    · rw [indicator_of_mem h]; exact hz h
    · rw [indicator_of_notMem h]
  exact (SharpSteklov.euclideanCoordinates_volumePreserving.symm SharpSteklov.euclideanCoordinates).quasiMeasurePreserving.ae H'

theorem bulk_weak_helmholtz_lap (K : CenteredRegion 2) {β lam : ℝ} {u : H1 K.region}
    (hu : WeakRobinEigen K β lam u) {φ : Point 2→ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hC : HasCompactSupport φ) (hD : tsupport φ⊆K.region.carrier) :
    (∫ z in K.region.carrier,bulkLap φ z * H1Mass K.region u z) =
      -lam*(∫ z in K.region.carrier,φ z * H1Mass K.region u z) := by
  unfold bulkLap
  simp_rw [Finset.sum_mul]
  rw [integral_finset_sum]
  · exact interior_weak_helmholtz K hu hφ hC hD
  · intro i hi
    have H : Continuous (bulkPartial i (bulkPartial i φ)) :=
      (partial_smooth_inf (partial_smooth_inf hφ i) i).continuous
    exact (cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet H).integrable_mul (q:=2)
      (Lp.memLp (H1Mass K.region u))

theorem planar_weak_helmholtz (K : CenteredRegion 2) {β lam : ℝ} {u : H1 K.region}
    (hu : WeakRobinEigen K β lam u) {φ : (ℝ×ℝ)→ℝ} (hφ : ContDiff ℝ ∞ φ)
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
  have H := bulk_weak_helmholtz_lap K hu hψ hψC hψD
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

#print axioms planar_zero_memLp
#print axioms planar_weak_helmholtz
end RobinFull
