import ASEPFiniteRangeArrowSecondDifference
import ASEPActualPalmPoissonMomentSummability
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeFiniteArrowIterateNormalized (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (hR:0<asepFiniteRangeFiniteArrowRate D p S)
    (F:(Site→Bool)→ℂ) (n:ℕ):
    asepFiniteRangeFiniteArrowIterate D p S F n=fun η=>(asepFiniteRangeFiniteArrowRate D p S:ℂ)^n*asepFiniteRangeArrowStepIterate D p S F n η:=by
  let R:=asepFiniteRangeFiniteArrowRate D p S
  have hRn:(R:ℂ)≠0:=by exact_mod_cast hR.ne'
  induction n with
  | zero=>funext η;simp [asepFiniteRangeFiniteArrowIterate,asepFiniteRangeArrowStepIterate]
  | succ n ih=>
    funext η
    rw [asepFiniteRangeFiniteArrowIterate,asepFiniteRangeArrowStepIterate,ih]
    have he:asepFiniteRangeFiniteArrowSum D p S (fun η=>(R:ℂ)^n*asepFiniteRangeArrowStepIterate D p S F n η) η=
        (R:ℂ)^n*asepFiniteRangeFiniteArrowSum D p S (asepFiniteRangeArrowStepIterate D p S F n) η:=by
      unfold asepFiniteRangeFiniteArrowSum
      simp_rw [←Finset.mul_sum,←mul_add,mul_left_comm (p _:ℂ) ((R:ℂ)^n)]
      rw [←Finset.mul_sum]
    rw [he]
    unfold asepFiniteRangeFiniteArrowStep
    change (R:ℂ)^n*asepFiniteRangeFiniteArrowSum D p S (asepFiniteRangeArrowStepIterate D p S F n) η=(R:ℂ)^(n+1)*((R:ℂ)⁻¹*asepFiniteRangeFiniteArrowSum D p S (asepFiniteRangeArrowStepIterate D p S F n) η)
    rw [pow_succ]
    field_simp

theorem asepFiniteRangeFiniteArrowPoissonNormalized (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (hR:0<asepFiniteRangeFiniteArrowRate D p S)
    (F:(Site→Bool)→ℂ) (t:ℝ) (η:Site→Bool):
    let R:=asepFiniteRangeFiniteArrowRate D p S
    asepFiniteRangeFiniteArrowPoisson D p S F t η=(Real.exp (-(R*t)):ℂ)*
      ∑'n:ℕ,(((R*t)^n/(n.factorial:ℝ):ℝ):ℂ)*asepFiniteRangeArrowStepIterate D p S F n η:=by
  unfold asepFiniteRangeFiniteArrowPoisson
  dsimp only
  congr 1
  apply tsum_congr
  intro n
  rw [asepFiniteRangeFiniteArrowIterateNormalized D p S hR F n,mul_pow]
  push_cast
  ring

#print axioms asepFiniteRangeFiniteArrowIterateNormalized
#print axioms asepFiniteRangeFiniteArrowPoissonNormalized
end
end ASEPTwoPin
