import ASEPFiniteRangeMarkedLocalGeneratorFactorialSup
import ASEPActualPalmFiniteArrowPoisson
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def asepFiniteRangeMarkedArrowIterate (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:ASEPFiniteRangeMarkedObservable D):ℕ→ASEPFiniteRangeMarkedObservable D
  | 0 =>F
  | n+1 =>asepFiniteRangeMarkedArrowSum D p S (asepFiniteRangeMarkedArrowIterate D p S F n)

theorem asepFiniteRangeMarkedArrowIterateBound (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (F:ASEPFiniteRangeMarkedObservable D) (M:ℝ) (hM:∀η,‖F η‖≤M) (n:ℕ) (η:ASEPFiniteRangeMarkedState D):
    ‖asepFiniteRangeMarkedArrowIterate D p S F n η‖≤(asepFiniteRangeFiniteArrowRate D p S)^n*M:=by
  induction n generalizing η with
  | zero=>simpa [asepFiniteRangeMarkedArrowIterate] using hM η
  | succ n ih=>
    calc
      _≤asepFiniteRangeFiniteArrowRate D p S*((asepFiniteRangeFiniteArrowRate D p S)^n*M):=
        asepFiniteRangeMarkedArrowSumBound D p hp S _ _ ih η
      _=_:=by rw [pow_succ];ring

def asepFiniteRangeMarkedArrowPoisson (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:ASEPFiniteRangeMarkedObservable D) (t:ℝ) (η:ASEPFiniteRangeMarkedState D):ℂ:=
  (Real.exp (-(asepFiniteRangeFiniteArrowRate D p S*t)):ℂ)*
    ∑'n:ℕ,((t^n/(n.factorial:ℝ):ℝ):ℂ)*asepFiniteRangeMarkedArrowIterate D p S F n η

theorem asepFiniteRangeMarkedArrowPoissonSummable (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (F:ASEPFiniteRangeMarkedObservable D) (M:ℝ) (hM:∀η,‖F η‖≤M) (t:ℝ) (ht:0≤t) (η:ASEPFiniteRangeMarkedState D):
    Summable (fun n:ℕ=>((t^n/(n.factorial:ℝ):ℝ):ℂ)*asepFiniteRangeMarkedArrowIterate D p S F n η):=by
  let R:=asepFiniteRangeFiniteArrowRate D p S
  apply ((Real.summable_pow_div_factorial (R*t)).mul_left M).of_norm_bounded
  intro n
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤t^n/(n.factorial:ℝ))]
  calc
    _≤(t^n/(n.factorial:ℝ))*(R^n*M):=mul_le_mul_of_nonneg_left (asepFiniteRangeMarkedArrowIterateBound D p hp S F M hM n η) (by positivity)
    _=_:=by rw [mul_pow];ring


#print axioms asepFiniteRangeMarkedArrowIterateBound
#print axioms asepFiniteRangeMarkedArrowPoissonSummable
end
end ASEPTwoPin
