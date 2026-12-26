import LondonActualCoulombUniform

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J:Type*} [Fintype J] [DecidableEq J]

def londonBlobGradient (grad:E→E)(y:E)(r:ℝ)(u:E):E:=
  (r^4)⁻¹ • grad (r⁻¹ • (u-y))

def londonSignedGradient (grad:E→E)(w:J→ℝ)(x:J→E)(r:J→ℝ)(T:Finset J)(u:E):E:=
  ∑j∈T,w j • londonBlobGradient grad (x j) (r j) u

theorem actual_london_blob_gradient_derivative
    (ζ:E→ℝ)(grad:E→E)(hDeriv:∀x,HasFDerivAt ζ (innerSL ℝ (grad x)) x)
    (y u:E){r:ℝ}(hr:0<r):
    HasFDerivAt (londonBlob ζ y r) (innerSL ℝ (londonBlobGradient grad y r u)) u:=by
  have hAff:HasFDerivAt (fun v:E=>r⁻¹ • (v-y)) (r⁻¹ • ContinuousLinearMap.id ℝ E) u:=
    ((hasFDerivAt_id u).sub_const y).const_smul _
  have hD:=(hDeriv (r⁻¹ • (u-y))).comp u hAff
  have H:=hD.const_mul (r^3)⁻¹
  convert H using 1
  ext v
  unfold londonBlobGradient
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
    smul_eq_mul,innerSL_apply,real_inner_smul_left,real_inner_smul_right]
  field_simp [hr.ne']

theorem actual_london_signed_gradient_derivative
    (ζ:E→ℝ)(grad:E→E)(hDeriv:∀x,HasFDerivAt ζ (innerSL ℝ (grad x)) x)
    (w:J→ℝ)(x:J→E)(r:J→ℝ)(hr:∀j,0<r j)(T:Finset J)(u:E):
    HasFDerivAt (londonSignedDensity ζ w x r T) (innerSL ℝ (londonSignedGradient grad w x r T u)) u:=by
  have H:∀j∈T,HasFDerivAt (fun v=>w j*londonBlob ζ (x j) (r j) v)
    (w j • innerSL ℝ (londonBlobGradient grad (x j) (r j) u)) u:=
    fun j _=>(actual_london_blob_gradient_derivative ζ grad hDeriv (x j) u (hr j)).const_mul (w j)
  convert HasFDerivAt.sum H using 1
  · funext v
    unfold londonSignedDensity
    simp only [Finset.sum_apply]
  · unfold londonSignedGradient
    rw [_root_.map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]

theorem actual_london_signed_gradient_continuous
    (grad:E→E)(hGrad:Continuous grad)(w:J→ℝ)(x:J→E)(r:J→ℝ)(T:Finset J):
    Continuous (londonSignedGradient grad w x r T):=by
  unfold londonSignedGradient londonBlobGradient
  fun_prop

/-- True finite signed smooth density and gradient: support in a
finite explicit ball, actual uniform norms and integrability. -/
theorem actual_london_signed_charge_bounds
    (ζ:E→ℝ)(grad:E→E)(hζ:Continuous ζ)(hGrad:Continuous grad)
    (hζI:Integrable ζ μ)(hGradI:Integrable grad μ)
    {B C:ℝ}(hB:0≤B)(hC:0≤C)(hBound:∀v,‖ζ v‖≤B)(hGBound:∀v,‖grad v‖≤C)
    (hSupp:∀v,1≤‖v‖→ζ v=0)(hGSupp:∀v,1≤‖v‖→grad v=0)
    (w:J→ℝ)(x:J→E)(r:J→ℝ)(hr:∀j,0<r j)(T:Finset J):
    let ρ:=londonSignedDensity ζ w x r T
    let g:=londonSignedGradient grad w x r T
    let R:=1+∑j∈T,(‖x j‖+r j)
    let Bρ:=∑j∈T,|w j| *(r j^3)⁻¹*B
    let Bg:=∑j∈T,|w j| *(r j^4)⁻¹*C
    Integrable ρ μ ∧ Integrable g μ ∧
      0≤Bρ ∧ 0≤Bg ∧ (∀u,‖ρ u‖≤Bρ) ∧ (∀u,‖g u‖≤Bg) ∧
      (∀u,R≤‖u‖→ρ u=0) ∧ (∀u,R≤‖u‖→g u=0):=by
  dsimp only
  have hBρ:0≤∑j∈T,|w j| *(r j^3)⁻¹*B:=Finset.sum_nonneg (fun j _=>by have H:=hr j;positivity)
  have hBg:0≤∑j∈T,|w j| *(r j^4)⁻¹*C:=Finset.sum_nonneg (fun j _=>by have H:=hr j;positivity)
  have hInt(j:J):Integrable (londonBlobGradient grad (x j) (r j)) μ:=by
    have H:=hGradI.comp_smul (inv_ne_zero (hr j).ne')
    have H1:Integrable (fun u=>grad ((r j)⁻¹ • (u-x j))) μ:=by
      simpa [Function.comp_def] using H.comp_sub_right (x j)
    exact H1.smul ((r j^4)⁻¹)
  refine ⟨integrable_finset_sum _ (fun j _=>(actual_london_blob_integrable μ ζ (x j) (hr j) hζI).const_mul (w j)),
    integrable_finset_sum _ (fun j _=>(hInt j).smul (w j)),hBρ,hBg,?_,?_,?_,?_⟩
  · intro u
    unfold londonSignedDensity
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>?_))
    unfold londonBlob
    have hj:=hr j
    rw [norm_mul,norm_mul,Real.norm_eq_abs (w j),Real.norm_of_nonneg (by positivity:0≤(r j^3)⁻¹),←mul_assoc]
    exact mul_le_mul_of_nonneg_left (hBound _) (by positivity)
  · intro u
    unfold londonSignedGradient
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>?_))
    unfold londonBlobGradient
    have hj:=hr j
    rw [norm_smul,norm_smul,Real.norm_eq_abs (w j),Real.norm_of_nonneg (by positivity:0≤(r j^4)⁻¹),←mul_assoc]
    exact mul_le_mul_of_nonneg_left (hGBound _) (by positivity)
  · intro u hu
    unfold londonSignedDensity
    apply Finset.sum_eq_zero
    intro j hj
    have H:‖x j‖+r j≤∑k∈T,(‖x k‖+r k):=Finset.single_le_sum (f:=fun k=>‖x k‖+r k) (fun k _=>add_nonneg (norm_nonneg _) (hr k).le) hj
    have H1:‖u‖≤‖u-x j‖+‖x j‖:=by simpa only [sub_add_cancel] using norm_add_le (u-x j) (x j)
    have hu':u∉ball (x j) (r j):=by
      intro h
      have H2:‖u-x j‖<r j:=by simpa [dist_eq_norm] using h
      linarith only [H,H1,H2,hu]
    rw [actual_london_blob_support ζ (x j) (hr j) hSupp u hu',mul_zero]
  · intro u hu
    unfold londonSignedGradient
    apply Finset.sum_eq_zero
    intro j hj
    have H:‖x j‖+r j≤∑k∈T,(‖x k‖+r k):=Finset.single_le_sum (f:=fun k=>‖x k‖+r k) (fun k _=>add_nonneg (norm_nonneg _) (hr k).le) hj
    have H1:‖u‖≤‖u-x j‖+‖x j‖:=by simpa only [sub_add_cancel] using norm_add_le (u-x j) (x j)
    have hu':r j≤‖u-x j‖:=by linarith only [H,H1,hu]
    have hU:1≤‖(r j)⁻¹ • (u-x j)‖:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hr j))]
      have HH:=mul_le_mul_of_nonneg_left hu' (inv_nonneg.mpr (hr j).le)
      simpa [(hr j).ne'] using HH
    unfold londonBlobGradient
    rw [hGSupp _ hU,smul_zero,smul_zero]

#print axioms actual_london_blob_gradient_derivative
#print axioms actual_london_signed_gradient_derivative
#print axioms actual_london_signed_gradient_continuous
#print axioms actual_london_signed_charge_bounds
end
end LondonLower
