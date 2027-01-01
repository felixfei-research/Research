import RobinCapsuleSmoothSpectrum
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Pointwise ContDiff
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2400000
def capSmoothLevel (d:ℕ) (D ε:ℝ) (hε:0<ε) (hD:ε<D/2) (n:ℕ) (z:Ambient d):ℝ :=
  capSmoothDefining d D ε (capSmoothDelta D ε n) ((D/capSmoothDiam d D ε hε hD n)⁻¹•z)/ε^2
theorem cap_smooth_level_strict (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) (n:ℕ):
    StrictConvexOn ℝ univ (capSmoothLevel d D ε hε hD n) := by
  let s:=D/capSmoothDiam d D ε hε hD n
  have hs:0<s:=div_pos (by linarith) (cap_smooth_diam_pos d hε hD n)
  have hc:=cap_smooth_defining_strict_convex d D ε (cap_smooth_delta_bounds (D:=D) (by linarith) hε n).1
  refine ⟨convex_univ,?_⟩
  intro x _ y _ hxy a b ha hb hab
  have hxy':s⁻¹•x≠s⁻¹•y:=by
    intro hh
    apply hxy
    have H:=congrArg (fun z:Ambient d=>s•z) hh
    simpa only [smul_smul,mul_inv_cancel₀ hs.ne',one_smul] using H
  have H:=hc.2 (mem_univ (s⁻¹•x)) (mem_univ (s⁻¹•y)) hxy' ha hb hab
  simp only [smul_eq_mul] at H
  unfold capSmoothLevel
  change capSmoothDefining d D ε _ (s⁻¹•(a•x+b•y))/ε^2 < _
  rw [smul_add,smul_comm s⁻¹ a,smul_comm s⁻¹ b]
  simp only [smul_eq_mul]
  have Hdiv:=div_lt_div_of_pos_right H (by positivity:0<ε^2)
  simpa only [add_div,mul_div_assoc] using Hdiv
theorem cap_smooth_regular (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) (n:ℕ):
    (capSmoothScale d D ε hε hD n).region.carrier={z | capSmoothLevel d D ε hε hD n z<1} ∧
    ContDiff ℝ ⊤ (capSmoothLevel d D ε hε hD n) ∧
    StrictConvex ℝ {z | capSmoothLevel d D ε hε hD n z≤1} ∧
    (∀ z,capSmoothLevel d D ε hε hD n z=1→fderiv ℝ (capSmoothLevel d D ε hε hD n) z≠0) := by
  let s:=D/capSmoothDiam d D ε hε hD n
  have hs:0<s:=div_pos (by linarith) (cap_smooth_diam_pos d hε hD n)
  let F:=capSmoothLevel d D ε hε hD n
  have hCD:ContDiff ℝ ⊤ F:=by
    unfold F capSmoothLevel
    exact ((cap_smooth_defining_smooth d D ε (cap_smooth_delta_bounds (D:=D) (by linarith) hε n).1).comp (by fun_prop)).div_const _
  have hc:=cap_smooth_level_strict d hε hD n
  have h0:F 0<1:=by
    have H:=cap_raw_smooth_origin d hε hD n
    change capSmoothDefining d D ε (capSmoothDelta D ε n) 0<ε^2 at H
    unfold F capSmoothLevel
    rw [smul_zero,div_lt_iff₀ (by positivity:0<ε^2),one_mul]
    exact H
  refine ⟨?_,hCD,?_,?_⟩
  · ext z
    change z∈s•capRawSmoothSet d D ε n ↔ F z<1
    unfold F capSmoothLevel
    rw [div_lt_iff₀ (by positivity:0<ε^2),one_mul]
    constructor
    · rintro ⟨v,hv,rfl⟩
      change capSmoothDefining d D ε _ (s⁻¹•(s•v))<ε^2
      rw [smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
      exact hv
    · intro hz
      exact ⟨s⁻¹•z,hz,by change s • (s⁻¹ • z)=z; rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]⟩
  · intro x hx y hy hxy a b ha hb hab
    have H:=hc.2 (mem_univ x) (mem_univ y) hxy ha hb hab
    simp only [smul_eq_mul] at H
    have hlt:F (a•x+b•y)<1:=H.trans_le (by change F x≤1 at hx; change F y≤1 at hy; linear_combination a*hx+b*hy+hab)
    exact interior_maximal (show {z | F z<1}⊆{z | F z≤1} from fun z hz=> (show F z<1 from hz).le) (isOpen_lt hCD.continuous continuous_const) hlt
  · intro z hz H
    have hC:ConvexOn ℝ univ (fun t:ℝ=>F (t•z)):=by
      refine ⟨convex_univ,?_⟩
      intro a _ b _ s t hs ht hab
      change F ((s*a+t*b)•z)≤s*F (a•z)+t*F (b•z)
      rw [add_smul,mul_smul,mul_smul]
      exact hc.convexOn.2 (mem_univ _) (mem_univ _) hs ht hab
    have hF:HasFDerivAt F (fderiv ℝ F z) z:=(hCD.differentiable (by simp) z).hasFDerivAt
    have hline:HasDerivAt (fun t:ℝ=>t•z) z 1:=by simpa using (hasDerivAt_id (1:ℝ)).smul_const z
    have hzero:HasDerivAt (fun t:ℝ=>F (t•z)) 0 1:=by
      have HC:=hF.comp_hasDerivAt_of_eq (1:ℝ) hline (by simp)
      simpa [F,H,Function.comp_def] using HC
    have ht:=hC.slope_le_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hzero
    change F z=1 at hz
    simp only [slope_def_field,one_smul,zero_smul,hz,sub_zero,div_one] at ht
    linarith
#print axioms cap_smooth_level_strict
#print axioms cap_smooth_regular
end RobinFull
