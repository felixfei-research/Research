import ASEPActualPalmFiniteArrowGenerator
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmFiniteArrowIterate (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:(Site→Bool)→ℂ):ℕ→(Site→Bool)→ℂ
  | 0 =>F
  | n+1 =>actualPalmFiniteArrowSum p S (actualPalmFiniteArrowIterate p S F n)

theorem actualPalmFiniteArrowRateNonneg (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site):
    0≤actualPalmFiniteArrowRate p S:=by
  unfold actualPalmFiniteArrowRate
  exact Finset.sum_nonneg (fun i _=>mul_nonneg (hp i) (by positivity))

theorem actualPalmFiniteArrowIterateBound (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (F:(Site→Bool)→ℂ) (M:ℝ) (hM:∀η,‖F η‖≤M) (n:ℕ) (η:Site→Bool):
    ‖actualPalmFiniteArrowIterate p S F n η‖≤(actualPalmFiniteArrowRate p S)^n*M:=by
  induction n generalizing η with
  | zero=>simpa [actualPalmFiniteArrowIterate] using hM η
  | succ n ih=>
    calc
      _≤actualPalmFiniteArrowRate p S*((actualPalmFiniteArrowRate p S)^n*M):=
        actualPalmFiniteArrowSumBound p hp S _ _ ih η
      _=_:=by rw [pow_succ];ring

def actualPalmFiniteArrowPoisson (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:(Site→Bool)→ℂ) (t:ℝ) (η:Site→Bool):ℂ:=
  (Real.exp (-(actualPalmFiniteArrowRate p S*t)):ℂ)*
    ∑'n:ℕ,((t^n/(n.factorial:ℝ):ℝ):ℂ)*actualPalmFiniteArrowIterate p S F n η

theorem actualPalmFiniteArrowPoissonSummable (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (F:(Site→Bool)→ℂ) (M:ℝ) (hM:∀η,‖F η‖≤M) (t:ℝ) (ht:0≤t) (η:Site→Bool):
    Summable (fun n:ℕ=>((t^n/(n.factorial:ℝ):ℝ):ℂ)*actualPalmFiniteArrowIterate p S F n η):=by
  let R:=actualPalmFiniteArrowRate p S
  apply ((Real.summable_pow_div_factorial (R*t)).mul_left M).of_norm_bounded
  intro n
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤t^n/(n.factorial:ℝ))]
  calc
    _≤(t^n/(n.factorial:ℝ))*(R^n*M):=mul_le_mul_of_nonneg_left (actualPalmFiniteArrowIterateBound p hp S F M hM n η) (by positivity)
    _=_:=by rw [mul_pow];ring

theorem actualPalmPoissonExponentialTail (x:ℝ) (hx:0≤x):
    ∑'n:ℕ,x^(n+2)/((n+2).factorial:ℝ)≤x^2*Real.exp x:=by
  have hs:=Real.summable_pow_div_factorial x
  have hs2:Summable (fun n:ℕ=>x^(n+2)/((n+2).factorial:ℝ)):=(summable_nat_add_iff 2).mpr hs
  have hmain:=hs.mul_left (x^2)
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div,←tsum_mul_left]
  apply hs2.tsum_le_tsum _ hmain
  intro n
  rw [pow_add,←mul_div_assoc,mul_comm (x^2) (x^n)]
  apply div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hx _) (sq_nonneg _)) (by positivity)
  exact_mod_cast Nat.factorial_le (by omega : n≤n+2)

#print axioms actualPalmFiniteArrowIterateBound
#print axioms actualPalmFiniteArrowPoissonSummable
#print axioms actualPalmPoissonExponentialTail
end
end ASEPTwoPin
