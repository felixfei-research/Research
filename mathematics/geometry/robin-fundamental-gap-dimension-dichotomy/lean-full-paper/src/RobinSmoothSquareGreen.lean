import RobinSurfaceIntrinsic
import RobinGradientEnergy
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff InnerProductSpace
namespace RobinFull
variable {dim:ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1800000
theorem smooth_square_green (K:CenteredRegion dim) (hd:0<dim) (i:Fin dim)
    {f F:Point dim→ℝ} (hf:ContDiff ℝ 1 f) (hfc:HasCompactSupport f) (hF:ContDiff ℝ 1 F):
    (∫ x,(bulkPartial i F x*f x^2+2*F x*f x*bulkPartial i f x) ∂BulkMeasure K.region.carrier)=
      ∫ x,outwardCovector K.region K.center x (EuclideanSpace.single i 1)*F x*f x^2 ∂surfaceMeasure K := by
  let g:=F*f^2
  have hg:ContDiff ℝ 1 g:=hF.mul (hf.pow 2)
  have hf2:HasCompactSupport (f^2):=by simpa [pow_two] using (hfc.mul_right :HasCompactSupport (f*f))
  have hgc:HasCompactSupport g:=hf2.mul_left
  obtain ⟨C,hC⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hgc hg le_rfl
  let v:=EuclideanSpace.single i (1:ℝ)
  have hD:Integrable (fun x=>lineDeriv ℝ g x v):=by
    have H:(fun x=>lineDeriv ℝ g x v)=(fun x=>fderiv ℝ g x v):=funext fun x=>(hg.differentiable (by simp) x).lineDeriv_eq_fderiv
    rw [H]
    exact ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport (hgc.fderiv_apply ℝ v)
  have H:=radial_surface_green_literal K.region K.inside hd v hC hgc hD
  have HD (x:Point dim):lineDeriv ℝ g x v=bulkPartial i F x*f x^2+2*F x*f x*bulkPartial i f x:=by
    rw [(hg.differentiable (by simp) x).lineDeriv_eq_fderiv]
    have H:=((hF.differentiable (by simp) x).hasFDerivAt.mul ((hf.differentiable (by simp) x).hasFDerivAt.pow 2)).fderiv
    change fderiv ℝ g x=_ at H
    rw [H]
    simp [bulkPartial,v]
    ring
  simp_rw [HD] at H
  rw [H]
  exact integral_congr_ae (ae_of_all _ fun x=>by change outwardCovector K.region K.center x v*(F x*f x^2)=_;unfold v;ring)
#print axioms smooth_square_green
end RobinFull
