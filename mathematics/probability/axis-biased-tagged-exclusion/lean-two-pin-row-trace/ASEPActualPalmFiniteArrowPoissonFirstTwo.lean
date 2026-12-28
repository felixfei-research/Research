import ASEPActualPalmFiniteArrowPoisson
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1800000

theorem actualPalmFiniteArrowPoissonFirstTwo (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (F:(Site→Bool)→ℂ) (M:ℝ) (hM:∀η,‖F η‖≤M) (t:ℝ) (ht:0≤t) (η:Site→Bool):
    let R:=actualPalmFiniteArrowRate p S
    ‖actualPalmFiniteArrowPoisson p S F t η-
      (Real.exp (-(R*t)):ℂ)*(F η+(t:ℂ)*actualPalmFiniteArrowSum p S F η)‖≤M*(R*t)^2:=by
  dsimp only
  let R:=actualPalmFiniteArrowRate p S
  have hR:0≤R:=actualPalmFiniteArrowRateNonneg p hp S
  have hM0:0≤M:=(norm_nonneg _).trans (hM η)
  let a:=fun n:ℕ=>((t^n/(n.factorial:ℝ):ℝ):ℂ)*actualPalmFiniteArrowIterate p S F n η
  have ha:Summable a:=actualPalmFiniteArrowPoissonSummable p hp S F M hM t ht η
  have he:(∑'n,a n)=F η+(t:ℂ)*actualPalmFiniteArrowSum p S F η+∑'n,a (n+2):=by
    rw [←ha.sum_add_tsum_nat_add 2]
    simp [a,Finset.sum_range_succ,actualPalmFiniteArrowIterate]
  unfold actualPalmFiniteArrowPoisson
  change ‖(Real.exp (-(R*t)):ℂ)*(∑'n,a n)-(Real.exp (-(R*t)):ℂ)*(F η+(t:ℂ)*actualPalmFiniteArrowSum p S F η)‖≤_
  rw [he,←mul_sub,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have has:Summable (fun n:ℕ=>a (n+2)):=(summable_nat_add_iff 2).mpr ha
  have hnorm:Summable (fun n:ℕ=>‖a (n+2)‖):=summable_norm_iff.mpr has
  have hbs:Summable (fun n:ℕ=>M*((R*t)^(n+2)/((n+2).factorial:ℝ))):=
    ((summable_nat_add_iff 2).mpr (Real.summable_pow_div_factorial (R*t))).mul_left M
  have hb:∀n:ℕ,‖a (n+2)‖≤M*((R*t)^(n+2)/((n+2).factorial:ℝ)):=by
    intro n
    unfold a
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤t^(n+2)/((n+2).factorial:ℝ))]
    calc
      _≤(t^(n+2)/((n+2).factorial:ℝ))*(R^(n+2)*M):=
        mul_le_mul_of_nonneg_left (actualPalmFiniteArrowIterateBound p hp S F M hM (n+2) η) (by positivity)
      _=_:=by rw [mul_pow];ring
  have htail:‖∑'n,a (n+2)‖≤M*((R*t)^2*Real.exp (R*t)):=by
    calc
      _≤∑'n,‖a (n+2)‖:=norm_tsum_le_tsum_norm hnorm
      _≤∑'n,M*((R*t)^(n+2)/((n+2).factorial:ℝ)):=Summable.tsum_le_tsum (f:=fun n:ℕ=>‖a (n+2)‖) (g:=fun n:ℕ=>M*((R*t)^(n+2)/((n+2).factorial:ℝ))) hb hnorm hbs
      _=M*(∑'n,(R*t)^(n+2)/((n+2).factorial:ℝ)):=by rw [tsum_mul_left]
      _≤_:=mul_le_mul_of_nonneg_left (actualPalmPoissonExponentialTail (R*t) (mul_nonneg hR ht)) hM0
  calc
    _≤Real.exp (-(R*t))*(M*((R*t)^2*Real.exp (R*t))):=
      mul_le_mul_of_nonneg_left htail (Real.exp_nonneg _)
    _=M*(R*t)^2:=by rw [Real.exp_neg];field_simp [Real.exp_ne_zero]

#print axioms actualPalmFiniteArrowPoissonFirstTwo
end
end ASEPTwoPin
