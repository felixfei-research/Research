import ASEPFiniteRangeFiniteArrowGenerator
import ASEPActualPalmFiniteArrowPoisson
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def asepFiniteRangeFiniteArrowIterate (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:(Site→Bool)→ℂ):ℕ→(Site→Bool)→ℂ
  | 0 =>F
  | n+1 =>asepFiniteRangeFiniteArrowSum D p S (asepFiniteRangeFiniteArrowIterate D p S F n)

theorem asepFiniteRangeFiniteArrowRateNonneg (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site):
    0≤asepFiniteRangeFiniteArrowRate D p S:=by
  unfold asepFiniteRangeFiniteArrowRate
  exact Finset.sum_nonneg (fun i _=>mul_nonneg (hp i) (by positivity))

theorem asepFiniteRangeFiniteArrowIterateBound (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (F:(Site→Bool)→ℂ) (M:ℝ) (hM:∀η,‖F η‖≤M) (n:ℕ) (η:Site→Bool):
    ‖asepFiniteRangeFiniteArrowIterate D p S F n η‖≤(asepFiniteRangeFiniteArrowRate D p S)^n*M:=by
  induction n generalizing η with
  | zero=>simpa [asepFiniteRangeFiniteArrowIterate] using hM η
  | succ n ih=>
    calc
      _≤asepFiniteRangeFiniteArrowRate D p S*((asepFiniteRangeFiniteArrowRate D p S)^n*M):=
        asepFiniteRangeFiniteArrowSumBound D p hp S _ _ ih η
      _=_:=by rw [pow_succ];ring

def asepFiniteRangeFiniteArrowPoisson (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:(Site→Bool)→ℂ) (t:ℝ) (η:Site→Bool):ℂ:=
  (Real.exp (-(asepFiniteRangeFiniteArrowRate D p S*t)):ℂ)*
    ∑'n:ℕ,((t^n/(n.factorial:ℝ):ℝ):ℂ)*asepFiniteRangeFiniteArrowIterate D p S F n η

theorem asepFiniteRangeFiniteArrowPoissonSummable (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (F:(Site→Bool)→ℂ) (M:ℝ) (hM:∀η,‖F η‖≤M) (t:ℝ) (ht:0≤t) (η:Site→Bool):
    Summable (fun n:ℕ=>((t^n/(n.factorial:ℝ):ℝ):ℂ)*asepFiniteRangeFiniteArrowIterate D p S F n η):=by
  let R:=asepFiniteRangeFiniteArrowRate D p S
  apply ((Real.summable_pow_div_factorial (R*t)).mul_left M).of_norm_bounded
  intro n
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤t^n/(n.factorial:ℝ))]
  calc
    _≤(t^n/(n.factorial:ℝ))*(R^n*M):=mul_le_mul_of_nonneg_left (asepFiniteRangeFiniteArrowIterateBound D p hp S F M hM n η) (by positivity)
    _=_:=by rw [mul_pow];ring


#print axioms asepFiniteRangeFiniteArrowIterateBound
#print axioms asepFiniteRangeFiniteArrowPoissonSummable
end
end ASEPTwoPin
