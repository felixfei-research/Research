import ASEPActualPalmMarkedCutoffLocality
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmMarkedArrowSumBound (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (F:ActualPalmMarkedObservable) (M:ℝ) (hM:∀η,‖F η‖≤M) (η:ActualPalmMarkedState):
    ‖actualPalmMarkedArrowSum p S F η‖≤actualPalmFiniteArrowRate p S*M:=by
  unfold actualPalmMarkedArrowSum actualPalmFiniteArrowRate
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i)]
  calc
    _≤p i*(‖∑x∈S i,F (actualPalmMarkedArrowUpdate (i,some x) η)‖+‖F (actualPalmMarkedArrowUpdate (i,none) η)‖):=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (hp i)
    _≤p i*((∑x∈S i,‖F (actualPalmMarkedArrowUpdate (i,some x) η)‖)+M):=
      mul_le_mul_of_nonneg_left (add_le_add (norm_sum_le _ _) (hM _)) (hp i)
    _≤p i*((∑x∈S i,M)+M):=mul_le_mul_of_nonneg_left (add_le_add_right (Finset.sum_le_sum (fun x hx=>hM _)) _) (hp i)
    _=_:=by rw [Finset.sum_const,nsmul_eq_mul];push_cast;ring

def actualPalmMarkedArrowIterate (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:ActualPalmMarkedObservable):ℕ→ActualPalmMarkedObservable
  | 0 =>F
  | n+1 =>actualPalmMarkedArrowSum p S (actualPalmMarkedArrowIterate p S F n)

theorem actualPalmMarkedArrowIterateBound (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (F:ActualPalmMarkedObservable) (M:ℝ) (hM:∀η,‖F η‖≤M) (n:ℕ) (η:ActualPalmMarkedState):
    ‖actualPalmMarkedArrowIterate p S F n η‖≤(actualPalmFiniteArrowRate p S)^n*M:=by
  induction n generalizing η with
  | zero=>simpa [actualPalmMarkedArrowIterate] using hM η
  | succ n ih=>
    calc
      _≤actualPalmFiniteArrowRate p S*((actualPalmFiniteArrowRate p S)^n*M):=
        actualPalmMarkedArrowSumBound p hp S _ _ ih η
      _=_:=by rw [pow_succ];ring

def actualPalmMarkedArrowPoisson (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:ActualPalmMarkedObservable) (t:ℝ) (η:ActualPalmMarkedState):ℂ:=
  (Real.exp (-(actualPalmFiniteArrowRate p S*t)):ℂ)*
    ∑'n:ℕ,((t^n/(n.factorial:ℝ):ℝ):ℂ)*actualPalmMarkedArrowIterate p S F n η

theorem actualPalmMarkedArrowPoissonSummable (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (F:ActualPalmMarkedObservable) (M:ℝ) (hM:∀η,‖F η‖≤M) (t:ℝ) (ht:0≤t) (η:ActualPalmMarkedState):
    Summable (fun n:ℕ=>((t^n/(n.factorial:ℝ):ℝ):ℂ)*actualPalmMarkedArrowIterate p S F n η):=by
  let R:=actualPalmFiniteArrowRate p S
  apply ((Real.summable_pow_div_factorial (R*t)).mul_left M).of_norm_bounded
  intro n
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤t^n/(n.factorial:ℝ))]
  calc
    _≤(t^n/(n.factorial:ℝ))*(R^n*M):=mul_le_mul_of_nonneg_left (actualPalmMarkedArrowIterateBound p hp S F M hM n η) (by positivity)
    _=_:=by rw [mul_pow];ring

#print axioms actualPalmMarkedArrowSumBound
#print axioms actualPalmMarkedArrowIterateBound
#print axioms actualPalmMarkedArrowPoissonSummable
end
end ASEPTwoPin
