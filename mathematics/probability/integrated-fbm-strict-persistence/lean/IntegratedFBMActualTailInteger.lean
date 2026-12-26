import IntegratedFBMActualTailConvex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd

namespace IntegratedFBM
noncomputable section
open Set Filter
open scoped Topology BigOperators

/-- Actual κ=0 Euler product via the complex sine product on the
imaginary axis; no Gamma asymptotic is used. -/
theorem actual_lamperti_euler_zero_shift {x:ℝ}(hx:0<x) :
    lampertiEulerProduct 0 x = Real.sinh (Real.pi*x)/(Real.pi*x) := by
  have hS:=Complex.tendsto_euler_sin_prod ((x:ℂ)*Complex.I)
  have factor(j:ℕ):
      ((1:ℂ)-((x:ℂ)*Complex.I)^2/((j:ℂ)+1)^2)=
        ((1+x^2*lampertiReciprocal 0 j:ℝ):ℂ) := by
    unfold lampertiReciprocal
    push_cast
    rw [mul_pow,Complex.I_sq]
    simp only [add_zero]
    rw [show (1+(j:ℂ))^2=((j:ℂ)+1)^2 by rw [add_comm]]
    ring
  have eqprod(n:ℕ):
      ((Real.pi:ℂ)*((x:ℂ)*Complex.I)*∏ j ∈ Finset.range n, ((1:ℂ)-((x:ℂ)*Complex.I)^2/((j:ℂ)+1)^2)).im=
      Real.pi*x*(∏ j ∈ Finset.range n,(1+x^2*lampertiReciprocal 0 j)) := by
    have P:(∏ j ∈ Finset.range n, ((1:ℂ)-((x:ℂ)*Complex.I)^2/((j:ℂ)+1)^2))=
        ((∏ j ∈ Finset.range n,(1+x^2*lampertiReciprocal 0 j):ℝ):ℂ):=by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl (fun j _=>factor j)
    rw [P]
    simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  have H : Tendsto (fun n:ℕ => Real.pi*x*(∏ j ∈ Finset.range n,(1+x^2*lampertiReciprocal 0 j))) atTop
      (𝓝 (Real.sinh (Real.pi*x))) := by
    have K:=Complex.continuous_im.continuousAt.tendsto.comp hS
    have eqL:(Complex.sin ((Real.pi:ℂ)*((x:ℂ)*Complex.I))).im=Real.sinh (Real.pi*x):=by
      rw [show (Real.pi:ℂ)*((x:ℂ)*Complex.I)=((Real.pi*x:ℝ):ℂ)*Complex.I by push_cast;ring,
        Complex.sin_mul_I]
      rw [←Complex.ofReal_sinh]
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
      ring
    rw [eqL] at K
    exact K.congr eqprod
  have hs:=lamperti_log_summable (x:=x) (show (0:ℝ)≤0 by norm_num)
  have hE : Tendsto (fun n:ℕ=> ∏ j ∈ Finset.range n,(1+x^2*lampertiReciprocal 0 j)) atTop
      (𝓝 (lampertiEulerProduct 0 x)) := by
    rw [actual_lamperti_euler_eq_exp (by norm_num : (0:ℝ)≤0)]
    have K:=Real.continuous_exp.continuousAt.tendsto.comp hs.hasSum.tendsto_sum_nat
    refine K.congr (fun n=>?_ )
    change Real.exp (∑ j ∈ Finset.range n,Real.log (1+x^2*lampertiReciprocal 0 j))= _
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl (fun j _=>Real.exp_log (lampertiFactor_pos 0 x j))
  have heq:=tendsto_nhds_unique (tendsto_const_nhds.mul hE) H
  exact (eq_div_iff (ne_of_gt (mul_pos Real.pi_pos hx))).2 (by rw [mul_comm]; exact heq)

theorem actual_normalized_lamperti_shift_succ {κ:ℝ}(hκ:0≤κ)(H x:ℝ):
    normalizedLampertiProduct H κ x=
      (1+x^2/((1+κ)^2))*normalizedLampertiProduct H (κ+1) x := by
  have hs:=lamperti_log_summable (x:=x) hκ
  have rest : lampertiLogSum κ x =
      Real.log (1+x^2/((1+κ)^2))+lampertiLogSum (κ+1) x := by
    unfold lampertiLogSum
    rw [hs.tsum_eq_zero_add]
    congr 1
    · simp [lampertiReciprocal,div_eq_mul_inv]
    · apply tsum_congr
      intro j
      congr 1
      unfold lampertiReciprocal
      push_cast
      ring_nf
  change normalizedLampertiKernel H x*lampertiEulerProduct κ x=
    (1+x^2/((1+κ)^2))*(normalizedLampertiKernel H x*lampertiEulerProduct (κ+1) x)
  rw [actual_lamperti_euler_eq_exp hκ,actual_lamperti_euler_eq_exp (by linarith :0≤κ+1),
    rest,Real.exp_add,Real.exp_log (by positivity)]
  ring

def lampertiTailThreshold : ℝ := max 1 (1/Real.pi)

theorem actual_tail_threshold_ge_one : 1≤lampertiTailThreshold := le_max_left _ _

/-- Uniform two-sided reciprocal tail at integer shift zero. -/
theorem actual_normalized_lamperti_zero_tail {H:ℝ}(hH:0<H)(hH':H<1) :
    ∃ l b:ℝ,0<l∧0<b∧∀ x:ℝ,lampertiTailThreshold≤x→
      l*x^(-(1:ℝ))≤normalizedLampertiProduct H 0 x∧
      normalizedLampertiProduct H 0 x≤b*x^(-(1:ℝ)) := by
  let q:ℝ:=(Real.sin (Real.pi*H))^2
  have hsin:0<Real.sin (Real.pi*H):=Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos hH) (by nlinarith [mul_lt_mul_of_pos_left hH' Real.pi_pos])
  have hq:0<q:=by dsimp [q];positivity
  have hq1:q≤1:=by
    dsimp [q];nlinarith [Real.sin_sq_add_cos_sq (Real.pi*H),sq_nonneg (Real.cos (Real.pi*H))]
  refine ⟨q/(2*Real.pi),2*q/Real.pi,by positivity,by positivity,?_⟩
  intro x hxT
  have hx:1≤x:=actual_tail_threshold_ge_one.trans hxT
  have hxp:0<x:=zero_lt_one.trans_le hx
  let s:ℝ:=Real.sinh (Real.pi*x)
  let c:ℝ:=Real.cosh (Real.pi*x)
  have hz:1≤Real.pi*x:=by
    have H:(1:ℝ)/Real.pi≤x:=(le_max_right _ _).trans hxT
    rw [mul_comm]; exact (div_le_iff₀ Real.pi_pos).mp H
  have hs:1≤s:=hz.trans (Real.self_le_sinh_iff.mpr (by positivity))
  have hsp:0<s:=zero_lt_one.trans_le hs
  have hc:0<c:=Real.cosh_pos _
  have hId:c^2-s^2=1:=Real.cosh_sq_sub_sinh_sq _
  have hsc:s≤c:=by nlinarith
  have hcs:c≤2*s:=by nlinarith
  have hden:0<s^2+q:=by positivity
  have H:normalizedLampertiProduct H 0 x = (c*s*q/(s^2+q))/(Real.pi*x):=by
    change normalizedLampertiKernel H x*lampertiEulerProduct 0 x=_
    rw [actual_lamperti_euler_zero_shift hxp]
    unfold normalizedLampertiKernel
    change c*q/(s^2+q)*(s/(Real.pi*x))=_
    ring
  have hlo:q/2≤c*s*q/(s^2+q):=by
    apply (le_div_iff₀ hden).2
    have hS:1≤s^2:=by nlinarith
    have hD:s^2≤c*s:=by nlinarith [mul_nonneg (sub_nonneg.mpr hsc) hsp.le]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1) hq.le,
      mul_nonneg (sub_nonneg.mpr hS) hq.le,
      mul_nonneg (sub_nonneg.mpr hD) hq.le]
  have hhi:c*s*q/(s^2+q)≤2*q:=by
    apply (div_le_iff₀ hden).2
    have hD:c*s≤2*s^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hcs) hsp.le]
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) hq.le,sq_nonneg q]
  rw [H,Real.rpow_neg hxp.le,Real.rpow_one]
  constructor
  · calc
      q/(2*Real.pi)*x⁻¹=(q/2)/(Real.pi*x):=by ring
      _≤_:=div_le_div_of_nonneg_right hlo (mul_pos Real.pi_pos hxp).le
  · calc
      _≤(2*q)/(Real.pi*x):=div_le_div_of_nonneg_right hhi (mul_pos Real.pi_pos hxp).le
      _=2*q/Real.pi*x⁻¹:=by ring

/-- Integer-shift normalized tails by the exact shift recurrence. -/
theorem actual_normalized_lamperti_nat_tail {H:ℝ}(hH:0<H)(hH':H<1)(n:ℕ) :
    ∃ l b:ℝ,0<l∧0<b∧∀ x:ℝ,lampertiTailThreshold≤x→
      l*x^(-(1+2*(n:ℝ)))≤normalizedLampertiProduct H n x∧
      normalizedLampertiProduct H n x≤b*x^(-(1+2*(n:ℝ))) := by
  induction n with
  | zero => simpa using actual_normalized_lamperti_zero_tail hH hH'
  | succ n ih =>
    obtain ⟨l,b,hl,hb,h⟩:=ih
    let d:ℝ:=(1+(n:ℝ))^2
    have hd:0<d:=by dsimp [d];positivity
    refine ⟨l/(1+1/d),b*d,by positivity,by positivity,?_⟩
    intro x hxT
    have hx:1≤x:=actual_tail_threshold_ge_one.trans hxT
    have hxp:0<x:=zero_lt_one.trans_le hx
    have hA:0<normalizedLampertiProduct H (n+1) x:=
      actual_normalized_product_positive hH hH' (by positivity)
    have he:=actual_normalized_lamperti_shift_succ (show 0≤(n:ℝ) by positivity) H x
    change normalizedLampertiProduct H n x=(1+x^2/d)*normalizedLampertiProduct H (n+1) x at he
    have hlo:x^2/d≤1+x^2/d:=by linarith
    have hhi:1+x^2/d≤(1+1/d)*x^2:=by
      have hh:1≤x^2:=by nlinarith
      calc
        1+x^2/d≤x^2+x^2/d:=add_le_add_right hh _
        _=_:=by ring
    have U:=h x hxT
    have hPow:x^(-(1+2*((n:ℝ)+1)))*x^2 = x^(-(1+2*(n:ℝ))) := by
      rw [←Real.rpow_natCast x 2,←Real.rpow_add hxp];congr 1;ring
    push_cast
    constructor
    · have hL:(l/(1+1/d)*x^(-(1+2*((n:ℝ)+1))))*((1+1/d)*x^2)≤
        normalizedLampertiProduct H (n+1) x*((1+1/d)*x^2):=by
        calc
          _=l*x^(-(1+2*(n:ℝ))):=by
            rw [show (l/(1+1/d)*x^(-(1+2*((n:ℝ)+1))))*((1+1/d)*x^2)=
              l*(x^(-(1+2*((n:ℝ)+1)))*x^2) by field_simp,hPow]
          _≤normalizedLampertiProduct H n x:=U.1
          _≤_:=by
            rw [he,mul_comm (normalizedLampertiProduct H (n+1) x)]
            exact mul_le_mul_of_nonneg_right hhi hA.le
      exact (mul_le_mul_iff_left₀ (by positivity :0<(1+1/d)*x^2)).mp hL
    · have hU:normalizedLampertiProduct H (n+1) x*(x^2/d)≤
        (b*d*x^(-(1+2*((n:ℝ)+1))))*(x^2/d):=by
        calc
          _≤normalizedLampertiProduct H n x:=by
            rw [he,mul_comm (normalizedLampertiProduct H (n+1) x)]
            exact mul_le_mul_of_nonneg_right hlo hA.le
          _≤b*x^(-(1+2*(n:ℝ))):=U.2
          _=_:=by rw [show (b*d*x^(-(1+2*((n:ℝ)+1))))*(x^2/d)=
              b*(x^(-(1+2*((n:ℝ)+1)))*x^2) by field_simp,hPow]
      exact (mul_le_mul_iff_left₀ (by positivity :0<x^2/d)).mp hU

end
end IntegratedFBM
#print axioms IntegratedFBM.actual_lamperti_euler_zero_shift
#print axioms IntegratedFBM.actual_normalized_lamperti_shift_succ
#print axioms IntegratedFBM.actual_normalized_lamperti_zero_tail
#print axioms IntegratedFBM.actual_normalized_lamperti_nat_tail
