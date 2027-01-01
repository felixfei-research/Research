import RobinCapsuleWeightComparison
import RobinCapsuleProjectedUncut
noncomputable section
open Set Filter MeasureTheory Real Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2100000
def capNormMass (d:ℕ) (D ε:ℝ) (f:Ambient d→ℝ):ℝ:=(∫ z in actualCapsule d D ε,f z^2)/ε^(d+1)
def capNormGrad (d:ℕ) (D ε:ℝ) (f:Ambient d→ℝ):ℝ:=(∫ z in actualCapsule d D ε,gradientSq f z)/ε^(d+1)
def capEndMass (d:ℕ) (D ε:ℝ) (f:Ambient d→ℝ):ℝ:=
  ∫ y in ball (0:CrossSection d) 1,halfHeight y*(f (capCrossPull d ε (D/2-ε+ε*halfHeight y,y))^2+f (capCrossPull d ε (-(D/2-ε+ε*halfHeight y),y))^2)
def capNormForm (d:ℕ) (D ε β:ℝ) (f:Ambient d→ℝ):ℝ:=capNormGrad d D ε f+β*capEndMass d D ε f
def capShift (d:ℕ) (ε β:ℝ):ℝ:=robinEigenvalue (capUnitBall d) (ε*β) 0/ε^2
theorem cap_norm_end_readout (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    (∫ z,(capsuleNormal d D ε z 0)^2*f z^2 ∂surfaceMeasure (capsuleActualCentered d D ε hε hD))/ε^(d+1)=capEndMass d D ε f := by
  rw [cap_projected_boundary d hε hD (hf.pow 2)]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hε.ne')
theorem cap_norm_mass_nonneg (d:ℕ) {D ε:ℝ} (hε:0<ε) (f:Ambient d→ℝ):0≤capNormMass d D ε f:=
  div_nonneg (integral_nonneg fun _=>sq_nonneg _) (pow_nonneg hε.le _)
theorem cap_norm_grad_nonneg (d:ℕ) {D ε:ℝ} (hε:0<ε) (f:Ambient d→ℝ):0≤capNormGrad d D ε f:=
  div_nonneg (integral_nonneg fun _=>Finset.sum_nonneg fun _ _=>sq_nonneg _) (pow_nonneg hε.le _)
theorem cap_end_mass_nonneg (d:ℕ) (D ε:ℝ) (f:Ambient d→ℝ):0≤capEndMass d D ε f:=
  integral_nonneg fun _=>mul_nonneg (sqrt_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
theorem cap_norm_form_nonneg (d:ℕ) {D ε β:ℝ} (hε:0<ε) (hβ:0≤β) (f:Ambient d→ℝ):0≤capNormForm d D ε β f:=
  add_nonneg (cap_norm_grad_nonneg d hε f) (mul_nonneg hβ (cap_end_mass_nonneg d D ε f))
#print axioms cap_norm_end_readout
#print axioms cap_norm_mass_nonneg
#print axioms cap_norm_grad_nonneg
#print axioms cap_end_mass_nonneg
#print axioms cap_norm_form_nonneg
end RobinFull
