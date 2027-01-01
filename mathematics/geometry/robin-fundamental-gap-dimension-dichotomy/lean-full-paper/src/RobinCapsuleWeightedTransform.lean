import RobinCapsuleFieldResidual
import RobinSmoothDriftForm
import RobinCompactH1Smooth
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
set_option maxHeartbeats 1700000
def capWeight {n:ℕ} (S:Finset (Fin n)) (ε η:ℝ) (x:Point n):ℝ:=exp (capLog S ε η x)
theorem cap_weight_smooth {n:ℕ} (S:Finset (Fin n)) (ε η:ℝ):ContDiff ℝ ∞ (capWeight S ε η):=contDiff_exp.comp (cap_log_smooth S ε η)
theorem cap_weight_pos {n:ℕ} (S:Finset (Fin n)) (ε η:ℝ) (x:Point n):0<capWeight S ε η x:=exp_pos _
theorem cap_weight_partial {n:ℕ} (S:Finset (Fin n)) {ε:ℝ} (hε:ε≠0) (η:ℝ) (x:Point n) (i:Fin n):
    bulkPartial i (capWeight S ε η) x=capWeight S ε η x*capDrift S ε η i x:=by
  have H:=((hasDerivAt_exp (capLog S ε η x)).comp_hasFDerivAt x (((cap_log_smooth S ε η).differentiable (by simp) x).hasFDerivAt))
  unfold bulkPartial
  change fderiv ℝ (exp∘capLog S ε η) x (EuclideanSpace.single i 1)=_
  rw [H.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change exp (capLog S ε η x)*bulkPartial i (capLog S ε η) x=_
  rw [cap_log_partial S hε]
  rfl
theorem cap_weighted_partial {n:ℕ} (S:Finset (Fin n)) {ε:ℝ} (hε:ε≠0) (η:ℝ) {f:Point n→ℝ} (hf:ContDiff ℝ 1 f) (x:Point n) (i:Fin n):
    bulkPartial i (fun y=>capWeight S ε η y*f y) x-capDrift S ε η i x*(capWeight S ε η x*f x)=
      capWeight S ε η x*bulkPartial i f x:=by
  have hd:=(cap_weight_smooth S ε η).differentiable (by simp) x
  have HH:=(hd.hasFDerivAt.mul ((hf.differentiable (by simp) x).hasFDerivAt)).fderiv
  unfold bulkPartial
  change fderiv ℝ (capWeight S ε η * f) x (EuclideanSpace.single i 1)-_=_
  rw [HH]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change capWeight S ε η x*bulkPartial i f x+f x*bulkPartial i (capWeight S ε η) x-_=_
  rw [cap_weight_partial S hε]
  unfold bulkPartial
  ring
theorem cap_weight_bounds {n:ℕ} (S:Finset (Fin n)) (ε:ℝ) {η:ℝ} (hη:η∈Icc (0:ℝ) 1) (x:Point n) (hx:capRadialSq S ε x∈Icc (0:ℝ) 1):
    exp (-η/2)≤capWeight S ε η x ∧ capWeight S ε η x≤1 := by
  unfold capWeight capLog capsuleLogRadial
  let s:=capRadialSq S ε x
  have hS0:0≤-s^2/4+s/2:=by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have hM:0<(S.card:ℝ)+2:=by positivity
  have hL: -η/2≤ -η*s/2+η^2*(-s^2/4+s/2)/(S.card+2):=by
    have H:=div_nonneg (mul_nonneg (sq_nonneg η) hS0) hM.le
    nlinarith [mul_nonneg hη.1 (sub_nonneg.mpr hx.2)]
  have hU:-η*s/2+η^2*(-s^2/4+s/2)/(S.card+2)≤0:=by
    have H:η^2*(-s^2/4+s/2)≤η*s/2*((S.card:ℝ)+2):=by
      have hs0:0≤s:=hx.1
      have hη0:0≤η:=hη.1
      have H1:η^2≤η:=by nlinarith [mul_nonneg hη.1 (sub_nonneg.mpr hη.2)]
      have H2:=mul_le_mul_of_nonneg_right H1 (show 0≤s/2 by linarith)
      have H3:=mul_le_mul_of_nonneg_left (show -s^2/4+s/2≤s/2 by nlinarith [sq_nonneg s]) (sq_nonneg η)
      have H4:=mul_le_mul_of_nonneg_left (show (1:ℝ)≤(S.card:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) S.card]) (show 0≤η*s/2 by positivity)
      linarith
    have H':η^2*(-s^2/4+s/2)/(S.card+2)≤η*s/2:=(div_le_iff₀ hM).2 H
    linarith
  exact ⟨Real.exp_le_exp.mpr hL,by simpa using Real.exp_le_exp.mpr hU⟩
#print axioms cap_weight_partial
#print axioms cap_weighted_partial
#print axioms cap_weight_bounds
end RobinFull
