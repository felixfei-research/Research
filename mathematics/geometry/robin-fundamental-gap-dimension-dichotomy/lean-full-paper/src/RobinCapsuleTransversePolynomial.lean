import RobinCapsuleTransverse
import RobinCapsulePhysical
noncomputable section
open Set MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
def capsuleLogRadial (m:ℕ) (η s:ℝ):ℝ:= -η*s/2+η^2*(-s^2/4+s/2)/(m+2)
def capsuleLogCoeff (m:ℕ) (η s:ℝ):ℝ:= -η+η^2*(1-s)/(m+2)
def capsuleTransverseBase (m:ℕ) (η:ℝ):ℝ:=m*η-η^2*m/(m+2)
theorem capsule_log_radial_deriv (m:ℕ) (η s:ℝ):HasDerivAt (capsuleLogRadial m η) (capsuleLogCoeff m η s/2) s:=by
  unfold capsuleLogRadial capsuleLogCoeff
  convert ((hasDerivAt_id s).const_mul (-η) |>.div_const 2).add ((((hasDerivAt_id s).pow 2).neg.div_const 4).add ((hasDerivAt_id s).div_const 2) |>.const_mul (η^2) |>.div_const (m+2)) using 1 <;> simp only [id_eq] <;> ring
theorem capsule_log_coeff_deriv (m:ℕ) (η s:ℝ):HasDerivAt (capsuleLogCoeff m η) (-η^2/(m+2)) s:=by
  unfold capsuleLogCoeff
  convert (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).const_mul (η^2) |>.div_const (m+2) |>.const_add (-η)) using 1 <;> ring
theorem capsule_log_coeff_bounds (m:ℕ) {η s:ℝ} (hη:η∈Icc (0:ℝ) 1) (hs:s∈Icc (0:ℝ) 1):
    -η≤capsuleLogCoeff m η s ∧ capsuleLogCoeff m η s≤0 := by
  have hm:0<(m:ℝ)+2:=by positivity
  have H:0≤η^2*(1-s)/((m:ℝ)+2):=div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hs.2)) hm.le
  have H':η^2*(1-s)/((m:ℝ)+2)≤η:=by
    apply (div_le_iff₀ hm).2
    have H1:η^2≤η:=by nlinarith [mul_nonneg hη.1 (sub_nonneg.mpr hη.2)]
    have H2:η^2*(1-s)≤η^2:=by nlinarith [mul_nonneg (sq_nonneg η) hs.1]
    have H3:η≤η*((m:ℝ)+2):=by nlinarith [mul_nonneg hη.1 (Nat.cast_nonneg (α:=ℝ) m)]
    linarith
  unfold capsuleLogCoeff
  exact ⟨by linarith,by linarith⟩
theorem capsule_transverse_residual (m:ℕ) {η s:ℝ} (hη:η∈Icc (0:ℝ) 1) (hs:s∈Icc (0:ℝ) 1):
    capsuleTransverseBase m η≤ -(m*capsuleLogCoeff m η s-2*η^2*s/(m+2))-(capsuleLogCoeff m η s)^2*s ∧
    -(m*capsuleLogCoeff m η s-2*η^2*s/(m+2))-(capsuleLogCoeff m η s)^2*s≤capsuleTransverseBase m η+2*η^3 := by
  let c:=capsuleLogCoeff m η s
  have hc:=capsule_log_coeff_bounds m hη hs
  have he:-(m*c-2*η^2*s/(m+2))-c^2*s=capsuleTransverseBase m η+(η^2-c^2)*s:=by
    unfold c capsuleLogCoeff capsuleTransverseBase
    have hm:(m:ℝ)+2≠0:=by positivity
    field_simp
    ring
  have h1:0≤η+c:=by dsimp [c];linarith [hc.1]
  have h2:0≤η-c:=by dsimp [c];linarith [hc.2,hη.1]
  have h3:η-c≤2*η:=by dsimp [c];linarith [hc.1]
  have hm:0<(m:ℝ)+2:=by positivity
  have h4:η+c≤η^2:=by
    unfold c capsuleLogCoeff
    have H:η^2*(1-s)/((m:ℝ)+2)≤η^2:=by
      apply (div_le_iff₀ hm).mpr
      nlinarith [mul_nonneg (sq_nonneg η) hs.1,mul_nonneg (sq_nonneg η) (Nat.cast_nonneg (α:=ℝ) m)]
    linarith
  have h5:0≤η^2-c^2:=by nlinarith [mul_nonneg h1 h2]
  have h6:η^2-c^2≤2*η^3:=by
    have H:=mul_le_mul h4 h3 h2 (sq_nonneg η)
    nlinarith
  change capsuleTransverseBase m η≤ -(m*c-2*η^2*s/(m+2))-c^2*s ∧ _≤_
  rw [he]
  exact ⟨by nlinarith [mul_nonneg h5 hs.1],by nlinarith [mul_le_mul_of_nonneg_left hs.2 h5]⟩
#print axioms capsule_log_radial_deriv
#print axioms capsule_log_coeff_deriv
#print axioms capsule_transverse_residual
end RobinFull
