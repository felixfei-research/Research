import RobinScaleSurface
import RobinScaleBulk
import RobinSmoothGraphFacts
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1600000

def scaleSmoothFun (a : ℝ) (f : Point dim→ℝ) (z : Point dim) := f (a⁻¹•z)

theorem scale_smooth_contDiff (a : ℝ) {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (scaleSmoothFun a f) := hf.comp (by fun_prop)

theorem scale_smooth_partial (a : ℝ) (ha : 0<a) {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f)
    (z : Point dim) (i : Fin dim) :
    bulkPartial i (scaleSmoothFun a f) (a•z)=a⁻¹*bulkPartial i f z := by
  have hS : HasFDerivAt (fun x : Point dim=>a⁻¹•x) (a⁻¹•ContinuousLinearMap.id ℝ (Point dim)) (a•z) := by
    simpa only [Pi.smul_apply,id_eq] using (hasFDerivAt_id (𝕜:=ℝ) (a•z)).const_smul a⁻¹
  have hz : a⁻¹•(a•z)=z := by rw [inv_smul_smul₀ ha.ne']
  have H : HasFDerivAt f (fderiv ℝ f z) (a⁻¹•(a•z)) := by
    rw [hz]
    exact (hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have h := (H.comp (a•z) hS).fderiv
  unfold bulkPartial
  change fderiv ℝ (f ∘ fun z : Point dim=>a⁻¹•z) (a•z) (EuclideanSpace.single i 1)=_
  rw [h,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]

theorem scale_smooth_mass_sq (K : CenteredRegion dim) (a : ℝ) (ha : 0<a)
    (f : Point dim→ℝ) (hf : ContDiff ℝ 1 f) :
    ‖H1Mass (scaledRegion K.region a ha) (H1SmoothValue _ (scaleSmoothFun a f) (scale_smooth_contDiff a hf))‖^2 =
      a^dim*‖H1Mass K.region (H1SmoothValue _ f hf)‖^2 := by
  rw [EndoConnected.endo_Lp_norm_sq,EndoConnected.endo_Lp_norm_sq]
  have h0 := H1_smooth_mass_ae (scaledRegion K.region a ha) (scaleSmoothFun a f) (scale_smooth_contDiff a hf)
  have h1 := H1_smooth_mass_ae K.region f hf
  rw [integral_congr_ae (h0.mono fun z hz=>congrArg (fun t : ℝ=>t^2) hz),integral_congr_ae (h1.mono fun z hz=>congrArg (fun t : ℝ=>t^2) hz)]
  rw [scale_bulk_integral K.region a ha _ ((scale_smooth_contDiff a hf).continuous.pow 2).measurable]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun z=>by simp [scaleSmoothFun,inv_smul_smul₀ ha.ne']
#print axioms scale_smooth_partial
#print axioms scale_smooth_mass_sq
end RobinFull
