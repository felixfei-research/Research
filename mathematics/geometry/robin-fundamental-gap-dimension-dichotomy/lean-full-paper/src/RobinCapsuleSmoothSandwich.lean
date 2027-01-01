import RobinCapsuleSmoothDefining
import RobinSmoothRegular
noncomputable section
open Set Filter MeasureTheory Metric Real
open scoped Topology NNReal ENNReal Pointwise
namespace RobinFull
open RobinCapsule RobinSmoothing
set_option maxHeartbeats 2500000
def capExactDefining (d:ℕ) (D ε:ℝ) (z:Ambient d):ℝ:=
  (∑ i:Fin (d+1),(z i.succ)^2)+(max 0 (z 0-(D/2-ε)))^2+(max 0 (-z 0-(D/2-ε)))^2
theorem cap_exact_defining_readout (d:ℕ) {D ε:ℝ} (hD:ε<D/2) (z:Ambient d):
    capExactDefining d D ε z=‖capsuleCross d z‖^2+capsuleAxialExcess D ε (capsuleAxial d z)^2 := by
  have ha:0<D/2-ε:=sub_pos.mpr hD
  have E:(∑ i:Fin (d+1),(z i.succ)^2)=‖capsuleCross d z‖^2:=by simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,capsule_cross_apply]
  unfold capExactDefining capsuleAxialExcess
  rw [E,capsule_axial_apply]
  by_cases hz:0≤z 0
  · rw [abs_of_nonneg hz,max_eq_left (show -z 0-(D/2-ε)≤0 by linarith),zero_pow (by decide:2≠0),add_zero]
  · rw [abs_of_nonpos (le_of_not_ge hz),max_eq_left (show z 0-(D/2-ε)≤0 by linarith),zero_pow (by decide:2≠0),add_zero]
theorem cap_exact_defining_mem (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) (z:Ambient d):
    z∈actualCapsule d D ε↔capExactDefining d D ε z<ε^2 := by
  rw [cap_exact_defining_readout d hD]
  exact capsule_mem_squared d hε hD.le z
theorem cap_exact_defining_scale (d:ℕ) {D ε t:ℝ} (hD:ε<D/2) (ht:0≤t) (ht1:t≤1) (z:Ambient d):
    capExactDefining d D ε (t•z)≤t^2*capExactDefining d D ε z := by
  let a:=D/2-ε
  have ha:0≤a:=(sub_pos.mpr hD).le
  have H (x:ℝ):max 0 (t*x-a)≤t*max 0 (x-a):=by
    apply max_le (mul_nonneg ht (le_max_left _ _))
    have HH:=mul_le_mul_of_nonneg_left (le_max_right 0 (x-a)) ht
    have HH':=mul_le_mul_of_nonneg_right ht1 ha
    linarith
  have H1:0≤max 0 (t*z 0-a):=le_max_left _ _
  have H2:0≤max 0 (t*(-z 0)-a):=le_max_left _ _
  have HS1: (max 0 (t*z 0-a))^2≤t^2*(max 0 (z 0-a))^2:=by
    have h:=(sq_le_sq₀ H1 (mul_nonneg ht (le_max_left _ _))).2 (H (z 0))
    rwa [mul_pow] at h
  have HS2: (max 0 (t*(-z 0)-a))^2≤t^2*(max 0 (-z 0-a))^2:=by
    have h:=(sq_le_sq₀ H2 (mul_nonneg ht (le_max_left _ _))).2 (H (-z 0))
    rwa [mul_pow] at h
  unfold capExactDefining
  simp only [PiLp.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum,neg_mul]
  rw [show -(t*z 0)=t*(-z 0) by ring]
  linarith only [HS1,HS2]
theorem cap_norm_bound (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {z:Ambient d} (hz:z∈actualCapsule d D ε):‖z‖≤D := by
  have h0:(0:Ambient d)∈actualCapsule d D ε:=(capsule_ball_in d (t:=0) ⟨by linarith,by linarith⟩) (by simp [onAxis,hε])
  have H:=capsule_dist_bound d hε hz h0
  rwa [dist_zero_right] at H
theorem cap_smooth_defining_lower (d:ℕ) (D ε:ℝ) {δ:ℝ} (hδ:0<δ) (z:Ambient d):
    capExactDefining d D ε z≤capSmoothDefining d D ε δ z := by
  have H1:=(sq_le_sq₀ (le_max_left 0 _) ((le_max_left 0 _).trans (cap_smooth_plus_bounds hδ (z 0-(D/2-ε))).1)).2 (cap_smooth_plus_bounds hδ (z 0-(D/2-ε))).1
  have H2:=(sq_le_sq₀ (le_max_left 0 _) ((le_max_left 0 _).trans (cap_smooth_plus_bounds hδ (-z 0-(D/2-ε))).1)).2 (cap_smooth_plus_bounds hδ (-z 0-(D/2-ε))).1
  unfold capExactDefining capSmoothDefining
  linarith [mul_nonneg hδ.le (sq_nonneg ‖z‖)]
def capSmoothErrorConstant (D:ℝ):ℝ:=D^2+2*(D+1)
theorem cap_smooth_defining_upper (d:ℕ) {D ε δ:ℝ} (hD:ε<D/2) (hD0:0<D) (hδ:0<δ) (hδ1:δ≤1) {z:Ambient d} (hz:‖z‖≤D):
    capSmoothDefining d D ε δ z≤capExactDefining d D ε z+δ*capSmoothErrorConstant D := by
  have hX:|z 0|≤D:=by
    apply ((sq_le_sq₀ (abs_nonneg _) hD0.le).1)
    rw [sq_abs]
    have H:(z 0)^2≤‖z‖^2:=by rw [EuclideanSpace.norm_sq_eq];simp only [Real.norm_eq_abs,sq_abs];exact Finset.single_le_sum (fun i _=>sq_nonneg (z i)) (Finset.mem_univ 0)
    exact H.trans ((sq_le_sq₀ (norm_nonneg _) hD0.le).2 hz)
  let a:=D/2-ε
  have ha:0≤a:=(sub_pos.mpr hD).le
  have H (x:ℝ) (hx:x≤D):
      capSmoothPlus δ (x-a)^2≤(max 0 (x-a))^2+δ*(D+1):=by
    have E:=cap_smooth_plus_bounds hδ (x-a)
    have hp:0≤max 0 (x-a):=le_max_left _ _
    have hM:max 0 (x-a)≤D:=max_le hD0.le (by linarith)
    have H1:capSmoothPlus δ (x-a)^2≤(max 0 (x-a)+δ/2)^2:=(sq_le_sq₀ (hp.trans E.1) (by positivity)).2 E.2
    nlinarith only [H1,mul_le_mul_of_nonneg_left hM hδ.le,mul_le_mul_of_nonneg_right hδ1 hδ.le]
  have h1:=H (z 0) (le_abs_self _ |>.trans hX)
  have h2:=H (-z 0) (neg_le_abs _ |>.trans hX)
  have h3:=mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg z) hD0.le).2 hz) hδ.le
  unfold capSmoothDefining capExactDefining capSmoothErrorConstant
  change _≤_
  linarith only [h1,h2,h3]
def capSmoothDelta (D ε:ℝ) (n:ℕ):ℝ:=ε^2*(1-shrink n)/(capSmoothErrorConstant D+ε^2+1)
def capRawSmoothSet (d:ℕ) (D ε:ℝ) (n:ℕ):Set (Ambient d):={z|capSmoothDefining d D ε (capSmoothDelta D ε n) z<ε^2}
theorem cap_smooth_delta_bounds {D ε:ℝ} (hD:0<D) (hε:0<ε) (n:ℕ):
    0<capSmoothDelta D ε n ∧ capSmoothDelta D ε n≤1 ∧ capSmoothDelta D ε n*capSmoothErrorConstant D≤ε^2*(1-shrink n) := by
  have hc:0<capSmoothErrorConstant D:=by unfold capSmoothErrorConstant;positivity
  have hb:=shrink_range n
  have hp:0<ε^2*(1-shrink n):=mul_pos (sq_pos_of_pos hε) (sub_pos.mpr hb.2)
  unfold capSmoothDelta
  refine ⟨div_pos hp (by positivity),?_,?_⟩
  · apply (div_le_one (by positivity)).2
    nlinarith [mul_nonneg (sq_nonneg ε) hb.1.le]
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg hp.le (sq_nonneg ε)]
theorem cap_smooth_sandwich (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) (n:ℕ):
    (fun z:Ambient d=>shrink n•z) '' actualCapsule d D ε⊆capRawSmoothSet d D ε n ∧ capRawSmoothSet d D ε n⊆actualCapsule d D ε := by
  have hD0:0<D:=by linarith
  have hδ:=cap_smooth_delta_bounds hD0 hε n
  have ht:=shrink_range n
  refine ⟨?_,?_⟩
  · rintro x ⟨z,hz,rfl⟩
    have hN:=cap_norm_bound d hε hD hz
    have hNz:‖shrink n•z‖≤D:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1];exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans hN
    have H:=cap_smooth_defining_upper d hD hD0 hδ.1 hδ.2.1 hNz
    have H':=cap_exact_defining_scale d hD ht.1.le ht.2.le z
    have hF:capExactDefining d D ε z<ε^2:=(cap_exact_defining_mem d hε hD z).1 hz
    have H3:=mul_lt_mul_of_pos_left hF (sq_pos_of_pos ht.1)
    change capSmoothDefining d D ε (capSmoothDelta D ε n) (shrink n•z)<ε^2
    have H4: (shrink n)^2*ε^2+ε^2*(1-shrink n)<ε^2:=by
      have E:=mul_pos (mul_pos (sq_pos_of_pos hε) ht.1) (sub_pos.mpr ht.2)
      nlinarith only [E]
    linarith only [H,H',H3,hδ.2.2,H4]
  · intro x hx
    exact (cap_exact_defining_mem d hε hD x).2 ((cap_smooth_defining_lower d D ε hδ.1 x).trans_lt hx)
#print axioms cap_exact_defining_mem
#print axioms cap_exact_defining_scale
#print axioms cap_norm_bound
#print axioms cap_smooth_defining_lower
#print axioms cap_smooth_defining_upper
#print axioms cap_smooth_delta_bounds
#print axioms cap_smooth_sandwich
end RobinFull
