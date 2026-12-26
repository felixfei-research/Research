import LondonActualGlobalUniformC6Lower
import LondonActualSmoothCompactL2Density
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace Convolution
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][MeasurableSpace X][BorelSpace X][FiniteDimensional ℝ X]
variable (ν:Measure X)[IsAddHaarMeasure ν]

def londonScalarConvolution (f φ:X→ℝ):X→ℝ:=
  f ⋆[ContinuousLinearMap.mul ℝ ℝ,ν] φ

lemma london_scalar_convolution_swap (f φ:X→ℝ)(x:X):
    londonScalarConvolution ν f φ x=∫y,φ y*f (x-y) ∂ν:=by
  unfold londonScalarConvolution
  rw [convolution_eq_swap (ContinuousLinearMap.mul ℝ ℝ)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change f (x-y)*φ y=φ y*f (x-y)
  ring

lemma london_directional_fderiv_value {φ:X→ℝ}(hφ:ContDiff ℝ 1 φ)(x v:X):
    deriv (fun t:ℝ=>φ (x+t•v)) 0=fderiv ℝ φ x v:=by
  have H:HasDerivAt (fun t:ℝ=>x+t•v) v 0:=by simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have h:HasFDerivAt φ (fderiv ℝ φ x) (x+(0:ℝ)•v):=by
    simpa using ((hφ.differentiable le_rfl) x).hasFDerivAt
  exact (h.comp_hasDerivAt 0 H).deriv

/-- Convolution of a distributional weak derivative with a genuine
compact C1 mollifier is exactly the ordinary derivative of the
smoothed function. No differentiability of the input function is
assumed. -/
theorem actual_london_weak_convolution_derivative (v:X)(f D φ:X→ℝ)
    (hf:MemLp f 2 ν)(hD:MemLp D 2 ν)(hW:londonWeakDirectional ν v f D)
    (hφ:ContDiff ℝ 1 φ)(hφS:HasCompactSupport φ):
    ContDiff ℝ 1 (londonScalarConvolution ν f φ) ∧
      ∀x:X, fderiv ℝ (londonScalarConvolution ν f φ) x v=londonScalarConvolution ν D φ x:=by
  let L:=ContinuousLinearMap.mul ℝ ℝ
  have hLoc:LocallyIntegrable f ν:=hf.locallyIntegrable (by norm_num)
  refine ⟨hφS.contDiff_convolution_right L hLoc hφ,?_⟩
  intro x
  have hd:(fderiv ℝ (londonScalarConvolution ν f φ) x)=
      (f ⋆[L.precompR X,ν] fderiv ℝ φ) x:=
    (hφS.hasFDerivAt_convolution_right L hLoc hφ x).fderiv
  rw [hd,convolution_precompR_apply L hLoc (hφS.fderiv ℝ) (hφ.continuous_fderiv le_rfl)]
  let g:=fun y:X=>φ (x-y)
  have hg:ContDiff ℝ 1 g:=hφ.comp (contDiff_const.sub contDiff_id)
  have hgS:HasCompactSupport g:=by
    let h:Homeomorph X X:=(Homeomorph.neg X).trans (Homeomorph.addLeft x)
    have he:⇑h=(fun y:X=>x-y):=by funext y;simp [h,sub_eq_add_neg]
    change HasCompactSupport (φ ∘ (fun y:X=>x-y))
    rw [←he]
    exact hφS.comp_homeomorph h
  have hgD(y:X):deriv (fun t:ℝ=>g (y+t•v)) 0=-(fderiv ℝ φ (x-y) v):=by
    have H:HasDerivAt (fun t:ℝ=>(x-y)+t•(-v)) (-v) 0:=by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (-v)).const_add (x-y)
    have h:HasFDerivAt φ (fderiv ℝ φ (x-y)) ((x-y)+(0:ℝ)•(-v)):=by
      simpa using ((hφ.differentiable le_rfl) (x-y)).hasFDerivAt
    have H1:HasDerivAt (fun t:ℝ=>φ ((x-y)+t•(-v))) (-(fderiv ℝ φ (x-y) v)) 0:=by
      simpa using h.comp_hasDerivAt 0 H
    have he:(fun t:ℝ=>g (y+t•v))=(fun t:ℝ=>φ ((x-y)+t•(-v))):=by
      funext t;unfold g;rw [smul_neg];congr 1;abel
    rw [he,H1.deriv]
  have H:=hW g hg hgS
  simp_rw [hgD,mul_neg,integral_neg,neg_neg] at H
  change (∫y:X,f y*fderiv ℝ φ (x-y) v ∂ν)=∫y:X,D y*φ (x-y) ∂ν
  exact H.symm

#print axioms actual_london_weak_convolution_derivative
end
end LondonLower
