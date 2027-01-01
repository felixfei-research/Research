import RobinPlanarAxialIntegrable
import RobinRectangularProfileWeak
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1600000
theorem profile_weak_derivative_lift (K : Region 2) (u : H1 K)
    {F G : ℝ→ℝ} (hF : H1Mass K u=ᵐ[BulkMeasure K.carrier] fun z=>F (euclideanX z))
    (hFm : Measurable F) (hG : Integrable G volume) (hGm : Measurable G)
    {a b C : ℝ} (hC : 0≤C) (hBox : ∀ z∈K.carrier,|euclideanY z|≤C)
    (hW : IntervalWeakDerivative (Ioo a b) F G) :
    ∀ᵐ z ∂BulkMeasure K.carrier,euclideanX z∈Ioo a b→partialMap K.carrier 0 u.val z=G (euclideanX z) := by
  let S:=K.carrier∩euclideanX ⁻¹' Ioo a b
  let μ:=BulkMeasure K.carrier
  have hS : IsOpen S:=K.open_carrier.inter (isOpen_Ioo.preimage euclideanX_lipschitz.continuous)
  let f:=fun z=>F (euclideanX z)
  let g:=fun z=>G (euclideanX z)
  let U:=H1Mass K u
  let V:=partialMap K.carrier 0 u.val
  have hGI:=planar_axial_integrable K hG hGm hC hBox
  have hDiff : Integrable (fun z=>V z-g z) μ:=((Lp.memLp V).integrable (by norm_num)).sub hGI
  have hloc : LocallyIntegrableOn (fun z=>V z-g z) S μ:=hDiff.locallyIntegrable.locallyIntegrableOn _
  have H := hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (fun φ hφ hφc hφs=>by
    have hSub : tsupport φ⊆K.carrier:=hφs.trans inter_subset_left
    have H:=graph_weak K u 0 φ (hφ.of_le (by simp)) hφc hSub
    rw [bulk_pair_integral,bulk_pair_integral] at H
    have hE : (∫ z,bulkPartial 0 φ z*U z ∂μ)=∫ z,bulkPartial 0 φ z*f z ∂μ := by
      apply integral_congr_ae
      filter_upwards [hF] with z hz
      rw [show U z=f z from hz]
    change (∫ z,φ z*V z ∂μ)=-(∫ z,bulkPartial 0 φ z*U z ∂μ) at H
    rw [hE] at H
    have hφB:=cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet hφ.continuous
    have hφD:=cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet
      (partial_continuous (hφ.of_le (by simp)) 0)
    have hD : Integrable (fun z=>bulkPartial 0 φ z*f z) μ:=by
      apply (hφD.integrable_mul (Lp.memLp U)).congr
      filter_upwards [hF] with z hz
      change bulkPartial 0 φ z*U z=bulkPartial 0 φ z*f z
      rw [show U z=f z from hz]
    have hφCont : Continuous φ := (show ContDiff ℝ ∞ φ from hφ).continuous
    obtain ⟨N,hB⟩:=hφc.isCompact.exists_bound_of_continuousOn hφCont.continuousOn
    have hB' : ∀ z,‖φ z‖≤max N 0 := by
      intro z
      by_cases hz:z∈tsupport φ
      · exact (hB z hz).trans (le_max_left _ _)
      · rw [Function.notMem_support.mp (fun h=>hz (subset_tsupport _ h)),norm_zero]
        exact le_max_right _ _
    have hI : Integrable (fun z=>φ z*g z) μ:=hGI.bdd_mul' hφ.continuous.aestronglyMeasurable (ae_of_all _ hB')
    have hDW := planar_zero_func_integrable K hD
    have hIW := planar_zero_func_integrable K hI
    have he : (∫ z,φ z*g z ∂μ)=-(∫ z,bulkPartial 0 φ z*f z ∂μ) := by
      rw [←planar_zero_func_integral,←planar_zero_func_integral]
      change (∫ z,planarZeroFunc K (fun z=>φ z*g z) z ∂((volume:Measure ℝ).prod volume))=
        -(∫ z,planarZeroFunc K (fun z=>bulkPartial 0 φ z*f z) z ∂((volume:Measure ℝ).prod volume))
      rw [integral_prod_symm _ hIW,integral_prod_symm _ hDW,←integral_neg]
      apply integral_congr_ae
      filter_upwards with y
      rw [planar_local_test_extend K hφ hSub,planar_local_partial_extend K hφ hSub]
      change (∫ x,φ (planeCart x y)*G x)=-(∫ x,bulkPartial 0 φ (planeCart x y)*F x)
      have hφx := planar_horizontal_slice_smooth hφ y
      have hφCx:=planar_horizontal_slice_compact hφc y
      have hφSx:=planar_slice_test_support_x hφc hφs y
      have HH:=hW _ hφx hφCx hφSx
      have HD (x : ℝ):deriv (fun t=>φ (planeCart t y)) x=bulkPartial 0 φ (planeCart x y):=
        (planar_horizontal_lineDeriv (hφ.of_le (by simp)) x y).deriv
      simp_rw [HD] at HH
      linarith
    have hVI : Integrable (fun z=>φ z*V z) μ:=hφB.integrable_mul (Lp.memLp V)
    change (∫ z,φ z*(V z-g z) ∂μ)=0
    simp_rw [mul_sub]
    rw [integral_sub hVI hI,H,he,sub_self])
  filter_upwards [H,ae_restrict_mem K.open_carrier.measurableSet] with z hz hzK hx
  exact sub_eq_zero.mp (hz ⟨hzK,hx⟩)
#print axioms profile_weak_derivative_lift
end RobinFull
