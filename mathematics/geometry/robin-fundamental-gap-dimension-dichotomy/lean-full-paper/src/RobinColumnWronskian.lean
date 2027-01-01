import RobinColumnAxialEquation
import RobinBoundedThinFluxLimit
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1200000
theorem planar_fiber_integrable_ae (K : Region 2) {f : Point 2→ℝ} (hf : Integrable f (BulkMeasure K.carrier)) :
    ∀ᵐ x ∂(volume:Measure ℝ),Integrable (fun y=>f (planeCart x y)) (volume.restrict (convexOpenFiber K x)) := by
  have H := (planar_zero_func_integrable K hf).prod_right_ae
  filter_upwards [H] with x h
  rw [convex_fiber_zero_func,integrable_indicator_iff (convex_open_fiber_open K x).measurableSet] at h
  exact h
theorem column_flux_wronskian_ae (K : Region 2) (u v : H1 K)
    (hU : H1Mass K u=ᵐ[BulkMeasure K.carrier] fun z=>columnProfile K u (euclideanX z))
    (hV : H1Mass K v=ᵐ[BulkMeasure K.carrier] fun z=>columnProfile K v (euclideanX z)) :
    planarFlux K u v=ᵐ[volume] fun x=>columnProfile K u x*columnMomentum K v x-columnProfile K v x*columnMomentum K u x := by
  have h1 := planar_fiber_ae K (measurableSet_eq_fun (Lp.stronglyMeasurable (H1Mass K u)).measurable
    ((column_profile_measurable K u).comp euclideanX_lipschitz.continuous.measurable)) hU
  have h2 := planar_fiber_ae K (measurableSet_eq_fun (Lp.stronglyMeasurable (H1Mass K v)).measurable
    ((column_profile_measurable K v).comp euclideanX_lipschitz.continuous.measurable)) hV
  have h3 := planar_fiber_integrable_ae K ((Lp.memLp (partialMap K.carrier 0 u.val)).integrable (by norm_num))
  have h4 := planar_fiber_integrable_ae K ((Lp.memLp (partialMap K.carrier 0 v.val)).integrable (by norm_num))
  filter_upwards [h1,h2,h3,h4] with x hU' hV' hu hv
  unfold planarFlux columnMomentum
  simp only [convex_fiber_integral]
  have he : (∫ y in convexOpenFiber K x,planarFluxField K u v (planeCart x y))=
      ∫ y in convexOpenFiber K x,columnProfile K u x*partialMap K.carrier 0 v.val (planeCart x y)-
        columnProfile K v x*partialMap K.carrier 0 u.val (planeCart x y) := by
    apply integral_congr_ae
    filter_upwards [hU',hV'] with y hU hV
    unfold planarFluxField
    rw [hU,hV]; simp only [Function.comp_apply,planeCart_x]
  rw [he,integral_sub (hv.const_mul _) (hu.const_mul _),integral_const_mul,integral_const_mul]
theorem column_wronskian_weak_zero (K : Region 2) (u v : H1 K)
    (hU : H1Mass K u=ᵐ[BulkMeasure K.carrier] fun z=>columnProfile K u (euclideanX z))
    (hV : H1Mass K v=ᵐ[BulkMeasure K.carrier] fun z=>columnProfile K v (euclideanX z))
    (hFlux : ∀ g : ℝ→ℝ,ContDiff ℝ ∞ g→HasCompactSupport g→
      (∫ z,g (euclideanX z)*planarFluxField K u v z ∂BulkMeasure K.carrier)=0) :
    ∀ᵐ x ∂(volume:Measure ℝ),columnProfile K u x*columnMomentum K v x-columnProfile K v x*columnMomentum K u x=0 := by
  have H:=FermionicReservoir.ae_zero_of_locallyIntegrable_scalar_smooth_tests (planarFlux K u v)
    (planar_slice_measurable K (by
      unfold planarFluxField
      exact ((Lp.stronglyMeasurable (H1Mass K u)).measurable.mul (Lp.stronglyMeasurable (partialMap K.carrier 0 v.val)).measurable).sub
        ((Lp.stronglyMeasurable (H1Mass K v)).measurable.mul (Lp.stronglyMeasurable (partialMap K.carrier 0 u.val)).measurable)))
    (planar_flux_integrable K u v).locallyIntegrable (fun g hg hgc=>by
      obtain ⟨C,hC,hCb⟩:=continuous_compact_abs_bound hg.continuous hgc
      have L:=planar_slice_test K (planar_flux_field_integrable K u v) g hg.continuous.measurable C hCb
      exact L.symm.trans (hFlux g hg hgc))
  filter_upwards [column_flux_wronskian_ae K u v hU hV,H] with x hx h0
  exact hx.symm.trans h0
#print axioms planar_fiber_integrable_ae
#print axioms column_flux_wronskian_ae
#print axioms column_wronskian_weak_zero
end RobinFull
