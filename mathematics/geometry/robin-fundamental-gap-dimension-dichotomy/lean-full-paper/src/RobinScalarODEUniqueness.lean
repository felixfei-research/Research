import RobinBoundedPrimitive
noncomputable section
open Set Filter
open scoped Topology
namespace RobinFull
set_option maxHeartbeats 1200000
theorem real_pair_ode_zero_interval {a b : ℝ} {F P A B : ℝ→ℝ}
    (hF : ∀ t∈Icc a b,HasDerivAt F (A t*P t) t)
    (hP : ∀ t∈Icc a b,HasDerivAt P (B t*F t) t)
    {C : ℝ} (hC : 0≤C) (hAB : ∀ t∈Icc a b, |A t+B t|≤C)
    {x y : ℝ} (hx : x∈Icc a b) (hy : y∈Icc a b) (hzF : F x=0) (hzP : P x=0) :
    F y=0 ∧ P y=0 := by
  let Z (t:ℝ):=F t^2+P t^2
  let Z' (t:ℝ):=2*(A t+B t)*F t*P t
  have hz (t:ℝ) (ht:t∈Icc a b) : HasDerivAt Z (Z' t) t := by
    convert ((hF t ht).pow 2).add ((hP t ht).pow 2) using 1 <;> simp [Z,Z'] <;> ring
  have hbound (t:ℝ) (ht:t∈Icc a b) : |Z' t|≤C*Z t := by
    have hsq : 2*|F t| * |P t|≤Z t:=by
      dsimp [Z]
      nlinarith [sq_nonneg (|F t| - |P t|),sq_abs (F t),sq_abs (P t)]
    calc
      |Z' t|=|A t+B t| * (2*|F t| * |P t|):=by simp [Z',abs_mul]; ring
      _≤C*(2*|F t| * |P t|):=mul_le_mul_of_nonneg_right (hAB t ht) (by positivity)
      _≤C*Z t:=mul_le_mul_of_nonneg_left hsq hC
  have hanti : AntitoneOn (fun t=>Real.exp (-C*t)*Z t) (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (f':=fun t=>Real.exp (-C*t)*(Z' t-C*Z t))
    · intro t ht
      have H:=((hasDerivAt_const t (-C)).mul (hasDerivAt_id t)).exp.mul (hz t ht)
      exact H.continuousAt.continuousWithinAt
    · intro t ht
      have H:=((hasDerivAt_const t (-C)).mul (hasDerivAt_id t)).exp.mul (hz t (interior_subset ht))
      apply HasDerivAt.hasDerivWithinAt
      convert H using 1 <;> simp <;> ring
    · intro t ht
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr ((le_abs_self _).trans (hbound t (interior_subset ht))))
  have hmono : MonotoneOn (fun t=>Real.exp (C*t)*Z t) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (f':=fun t=>Real.exp (C*t)*(Z' t+C*Z t))
    · intro t ht
      exact (((hasDerivAt_const t C).mul (hasDerivAt_id t)).exp.mul (hz t ht)).continuousAt.continuousWithinAt
    · intro t ht
      have H:=((hasDerivAt_const t C).mul (hasDerivAt_id t)).exp.mul (hz t (interior_subset ht))
      apply HasDerivAt.hasDerivWithinAt
      convert H using 1 <;> simp <;> ring
    · intro t ht
      exact mul_nonneg (Real.exp_pos _).le (by linarith [(neg_abs_le (Z' t)),hbound t (interior_subset ht)])
  have hxz : Z x=0:=by simp [Z,hzF,hzP]
  have hyz : Z y≤0 := by
    rcases le_total x y with hxy|hyx
    · have hh:=hanti hx hy hxy
      change Real.exp (-C*y)*Z y≤Real.exp (-C*x)*Z x at hh
      rw [hxz,mul_zero] at hh
      exact nonpos_of_mul_nonpos_right hh (Real.exp_pos _)
    · have hh:=hmono hy hx hyx
      change Real.exp (C*y)*Z y≤Real.exp (C*x)*Z x at hh
      rw [hxz,mul_zero] at hh
      exact nonpos_of_mul_nonpos_right hh (Real.exp_pos _)
  dsimp [Z] at hyz
  constructor <;> nlinarith [sq_nonneg (F y),sq_nonneg (P y)]
#print axioms real_pair_ode_zero_interval
end RobinFull
