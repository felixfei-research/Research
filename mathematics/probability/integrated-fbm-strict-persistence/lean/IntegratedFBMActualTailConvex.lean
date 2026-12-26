import IntegratedFBMActualWeakWall
import Mathlib.Analysis.Convex.Deriv

namespace IntegratedFBM
noncomputable section
open Set Filter
open scoped Topology BigOperators

/-- Convexity of the logarithm of each positive Euler factor in its
shifted positive denominator. -/
theorem actual_euler_factor_log_convex (x : ℝ) :
    ConvexOn ℝ (Ioi (0:ℝ)) (fun t=>Real.log (1+x^2/t^2)) := by
  let f : ℝ→ℝ := fun t => Real.log (t^2+x^2)-2*Real.log t
  let f' : ℝ→ℝ := fun t => 2*t/(t^2+x^2)-2/t
  let f'' : ℝ→ℝ := fun t => 2*(x^2-t^2)/(t^2+x^2)^2+2/t^2
  have first(t:ℝ)(ht:0<t):HasDerivAt f (f' t) t := by
    have hp:0<t^2+x^2:=by positivity
    have h0:HasDerivAt (fun u:ℝ=>u^2+x^2) (2*t) t:=by
      convert (((hasDerivAt_id t).pow 2).add_const (x^2)) using 1; simp
    have hl:HasDerivAt (fun u:ℝ=>Real.log (u^2+x^2)) ((t^2+x^2)⁻¹*(2*t)) t :=
      by
        have H:HasDerivAt Real.log (t^2+x^2)⁻¹ (t^2+x^2):=
          Real.hasDerivAt_log (ne_of_gt hp)
        convert H.comp t h0 using 1
    have hr:HasDerivAt (fun u:ℝ=>2*Real.log u) (2*t⁻¹) t :=
      (Real.hasDerivAt_log (ne_of_gt ht)).const_mul 2
    convert hl.sub hr using 1
    unfold f'
    ring
  have second(t:ℝ)(ht:0<t):HasDerivAt f' (f'' t) t := by
    have hp:0<t^2+x^2:=by positivity
    have h0:HasDerivAt (fun u:ℝ=>u^2+x^2) (2*t) t:=by
      convert (((hasDerivAt_id t).pow 2).add_const (x^2)) using 1; simp
    have hnum:HasDerivAt (fun u:ℝ=>2*u) 2 t:=by simpa using (hasDerivAt_id t).const_mul 2
    have h1:=hnum.div h0 (ne_of_gt hp)
    have h2:HasDerivAt (fun u:ℝ=>2/u) ((0*t-2*1)/t^2) t:=
      (hasDerivAt_const t (2:ℝ)).div (hasDerivAt_id t) (ne_of_gt ht)
    convert h1.sub h2 using 1
    unfold f''
    ring
  have nonneg(t:ℝ)(ht:0<t):0≤f'' t := by
    have hp:0<t^2+x^2:=by positivity
    unfold f''
    calc
      0≤ (2*x^2*(3*t^2+x^2))/(t^2*(t^2+x^2)^2) := by positivity
      _ = _ := by field_simp [ne_of_gt ht,ne_of_gt hp];ring
  have hcv:ConvexOn ℝ (Ioi (0:ℝ)) f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi (0:ℝ))
    · exact (fun t ht=>(first t ht).continuousAt.continuousWithinAt)
    · intro t ht
      rw [interior_Ioi] at ht
      exact (first t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      exact (second t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      exact nonneg t ht
  apply hcv.congr
  intro t ht
  have htp:0<t:=ht
  have hsq:0<t^2:=by positivity
  have hp:0<t^2+x^2:=by positivity
  unfold f
  change Real.log (t^2+x^2)-2*Real.log t=Real.log (1+x^2/t^2)
  rw [show 1+x^2/t^2=(t^2+x^2)/t^2 by field_simp]
  rw [Real.log_div (ne_of_gt hp) (ne_of_gt hsq),Real.log_pow]
  norm_num

theorem actual_lamperti_log_sum_convex (x:ℝ) :
    ConvexOn ℝ (Ici (0:ℝ)) (fun κ => lampertiLogSum κ x) := by
  refine ⟨convex_Ici _,?_⟩
  intro κ₁ hk₁ κ₂ hk₂ a b ha hb hab
  have hκ₁:0≤κ₁:=hk₁
  have hκ₂:0≤κ₂:=hk₂
  have hκ:0≤a*κ₁+b*κ₂:=by positivity
  change lampertiLogSum (a*κ₁+b*κ₂) x ≤ a*lampertiLogSum κ₁ x+b*lampertiLogSum κ₂ x
  unfold lampertiLogSum
  rw [←tsum_mul_left,←tsum_mul_left]
  rw [←(lamperti_log_summable (x:=x) hκ₁ |>.mul_left a).tsum_add
    (lamperti_log_summable (x:=x) hκ₂ |>.mul_left b)]
  apply (lamperti_log_summable (x:=x) hκ).tsum_le_tsum _ _
  · intro j
    let t₁:=1+κ₁+(j:ℝ)
    let t₂:=1+κ₂+(j:ℝ)
    have ht₁:0<t₁:=by dsimp [t₁];positivity
    have ht₂:0<t₂:=by dsimp [t₂];positivity
    have hc: a*t₁+b*t₂=1+(a*κ₁+b*κ₂)+(j:ℝ):=by
      dsimp [t₁,t₂]; nlinarith [congrArg (fun z:ℝ=>z*(j:ℝ)) hab]
    have H:Real.log (1+x^2/(a*t₁+b*t₂)^2)≤
        a*Real.log (1+x^2/t₁^2)+b*Real.log (1+x^2/t₂^2):=
      (actual_euler_factor_log_convex x).2 ht₁ ht₂ ha hb hab
    rw [hc] at H
    simpa [t₁,t₂,lampertiReciprocal,div_eq_mul_inv] using H
  · exact ((lamperti_log_summable (x:=x) hκ₁).mul_left a).add
      ((lamperti_log_summable (x:=x) hκ₂).mul_left b)

/-- The logarithm of the complete normalized spectral density is convex
in κ; the fixed H kernel does not affect the convexity. -/
theorem actual_lamperti_product_log_convex {H:ℝ}(hH:0<H)(hH':H<1)(x:ℝ) :
    ConvexOn ℝ (Ici (0:ℝ)) (fun κ=>Real.log (normalizedLampertiProduct H κ x)) := by
  have hK:0<normalizedLampertiKernel H x:=normalizedLampertiKernel_pos hH hH'
  have C:ConvexOn ℝ (Ici (0:ℝ)) (fun κ=>Real.log (normalizedLampertiKernel H x)+lampertiLogSum κ x):=
    (convexOn_const _ (convex_Ici _)).add (actual_lamperti_log_sum_convex x)
  apply C.congr
  intro κ hκ
  change Real.log (normalizedLampertiKernel H x)+lampertiLogSum κ x =
    Real.log (normalizedLampertiKernel H x*lampertiEulerProduct κ x)
  rw [actual_lamperti_euler_eq_exp hκ,Real.log_mul (ne_of_gt hK) (ne_of_gt (Real.exp_pos _)),Real.log_exp]

end
end IntegratedFBM
#print axioms IntegratedFBM.actual_euler_factor_log_convex
#print axioms IntegratedFBM.actual_lamperti_log_sum_convex
#print axioms IntegratedFBM.actual_lamperti_product_log_convex
