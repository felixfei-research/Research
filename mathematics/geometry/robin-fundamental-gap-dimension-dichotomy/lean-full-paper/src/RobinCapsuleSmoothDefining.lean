import RobinCapsuleSmoothPositivePart
noncomputable section
open Set Filter MeasureTheory Real Metric
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2400000
def capSmoothDefining (d:ℕ) (D ε δ:ℝ) (z:Ambient d):ℝ:=
  (∑ i:Fin (d+1),(z i.succ)^2)+capSmoothPlus δ (z 0-(D/2-ε))^2+
    capSmoothPlus δ (-z 0-(D/2-ε))^2+δ*‖z‖^2
theorem cap_smooth_defining_smooth (d:ℕ) (D ε:ℝ) {δ:ℝ} (hδ:0<δ):ContDiff ℝ ⊤ (capSmoothDefining d D ε δ) := by
  unfold capSmoothDefining
  have hP:=cap_smooth_plus_smooth hδ
  have hX (i:Fin (d+2)):ContDiff ℝ ⊤ (fun z:Ambient d=>z i):=(capCoordinate i).contDiff
  apply ContDiff.add
  · apply ContDiff.add
    · apply ContDiff.add
      · apply ContDiff.sum
        intro i hi
        exact (hX i.succ).pow 2
      · exact (hP.comp ((hX 0).sub contDiff_const)).pow 2
    · exact (hP.comp ((hX 0).neg.sub contDiff_const)).pow 2
  · exact contDiff_const.mul (contDiff_norm_sq ℝ)
theorem cap_strict_norm_sq_mul {n:ℕ} {δ:ℝ} (hδ:0<δ):
    StrictConvexOn ℝ univ (fun z:Point n=>δ*‖z‖^2) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [smul_eq_mul]
  rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hb,real_inner_smul_left,real_inner_smul_right,mul_pow,mul_pow]
  have H:0<‖x-y‖^2:=sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
  have H1:=norm_sub_sq_real x y
  have H2:δ*(a^2*‖x‖^2+2*(a*(b*⟪x,y⟫_ℝ))+b^2*‖y‖^2)=a*(δ*‖x‖^2)+b*(δ*‖y‖^2)-δ*a*b*‖x-y‖^2:=by
    rw [H1]
    have E:a=1-b:=by linarith
    rw [E];ring
  rw [H2]
  exact sub_lt_self _ (mul_pos (mul_pos (mul_pos hδ ha) hb) H)
theorem cap_smooth_defining_strict_convex (d:ℕ) (D ε:ℝ) {δ:ℝ} (hδ:0<δ):
    StrictConvexOn ℝ univ (capSmoothDefining d D ε δ) := by
  have hCv:ConvexOn ℝ univ (capSmoothPlus δ):=cap_smooth_plus_convex hδ
  have hSq:ConvexOn ℝ univ (fun x=>capSmoothPlus δ x^2):=hCv.pow (fun x hx=>(le_max_left 0 x).trans (cap_smooth_plus_bounds hδ x).1) 2
  have hX (i:Fin (d+2)):ConvexOn ℝ univ (fun z:Ambient d=>(z i)^2):=by
    refine ⟨convex_univ,?_⟩
    intro x hx y hy a b ha hb hab
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    have H:=mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i-y i))
    have E:a=1-b:=by linarith
    nlinarith only [H,congrArg (fun t=>t*(x i)^2) hab,congrArg (fun t=>t*(y i)^2) hab,
      congrArg (fun t=>t*a*(x i)^2) hab,congrArg (fun t=>t*b*(y i)^2) hab]
  have hY:ConvexOn ℝ univ (fun z:Ambient d=>∑ i:Fin (d+1),(z i.succ)^2):=by
    refine ⟨convex_univ,?_⟩
    intro x hx y hy a b ha hb hab
    simp_rw [smul_eq_mul,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _=>(hX i.succ).2 hx hy ha hb hab
  have hA:ConvexOn ℝ univ (fun z:Ambient d=>capSmoothPlus δ (z 0-(D/2-ε))^2):=by
    refine ⟨convex_univ,?_⟩
    intro x hx y hy a b ha hb hab
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    rw [show a*x 0+b*y 0-(D/2-ε)=a*(x 0-(D/2-ε))+b*(y 0-(D/2-ε)) by ring_nf;linear_combination (D/2-ε)*hab]
    exact hSq.2 (mem_univ _) (mem_univ _) ha hb hab
  have hB:ConvexOn ℝ univ (fun z:Ambient d=>capSmoothPlus δ (-z 0-(D/2-ε))^2):=by
    refine ⟨convex_univ,?_⟩
    intro x hx y hy a b ha hb hab
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    rw [show -(a*x 0+b*y 0)-(D/2-ε)=a*(-x 0-(D/2-ε))+b*(-y 0-(D/2-ε)) by ring_nf;linear_combination (D/2-ε)*hab]
    exact hSq.2 (mem_univ _) (mem_univ _) ha hb hab
  exact (((hY.add hA).add hB).add_strictConvexOn (cap_strict_norm_sq_mul hδ))
#print axioms cap_smooth_defining_smooth
#print axioms cap_strict_norm_sq_mul
#print axioms cap_smooth_defining_strict_convex
end RobinFull
