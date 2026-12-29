import ASEPFiniteRangeLocalGeneratorFactorialSup
import ASEPActualPalmArrowBinomialExpansion
import ASEPFiniteRangeFiniteArrowPoisson
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def asepFiniteRangeUnnormalizedArrowLinear (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site):Module.End ℂ ActualPalmObservable:=
  asepFiniteRangeLocalGeneratorLinear D p S+(asepFiniteRangeFiniteArrowRate D p S:ℂ) • (1:Module.End ℂ ActualPalmObservable)

theorem asepFiniteRangeUnnormalizedArrowLinearApply (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:ActualPalmObservable):
    asepFiniteRangeUnnormalizedArrowLinear D p S F=asepFiniteRangeFiniteArrowSum D p S F:=by
  funext η
  change asepFiniteRangeFiniteLocalGenerator D p S F η+(asepFiniteRangeFiniteArrowRate D p S:ℂ)*F η=_
  unfold asepFiniteRangeFiniteLocalGenerator
  ring

theorem asepFiniteRangeUnnormalizedArrowLinearPower (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:ActualPalmObservable) (n:ℕ):
    (asepFiniteRangeUnnormalizedArrowLinear D p S^n) F=asepFiniteRangeFiniteArrowIterate D p S F n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [pow_succ',Module.End.mul_apply,ih,asepFiniteRangeUnnormalizedArrowLinearApply,asepFiniteRangeFiniteArrowIterate]

theorem asepFiniteRangeArrowBinomialExpansion (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:ActualPalmObservable) (n:ℕ) (η:Site→Bool):
    asepFiniteRangeFiniteArrowIterate D p S F n η=
      ∑k∈Finset.range (n+1),((n.choose k:ℕ):ℂ)*(asepFiniteRangeFiniteArrowRate D p S:ℂ)^(n-k)*
       (asepFiniteRangeLocalGeneratorLinear D p S^k) F η:=by
  let R:ℂ:=(asepFiniteRangeFiniteArrowRate D p S:ℂ)
  let L:=asepFiniteRangeLocalGeneratorLinear D p S
  have hc:Commute L (R • (1:Module.End ℂ ActualPalmObservable)):=Commute.one_right L |>.smul_right R
  rw [←asepFiniteRangeUnnormalizedArrowLinearPower]
  unfold asepFiniteRangeUnnormalizedArrowLinear
  change ((L+R • (1:Module.End ℂ ActualPalmObservable))^n) F η=_
  rw [hc.add_pow]
  simp only [LinearMap.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_pow,one_pow,Module.End.mul_apply]
  have he:((L^k)*(R^(n-k) • (1:Module.End ℂ ActualPalmObservable))*(n.choose k:Module.End ℂ ActualPalmObservable)) F η=
      (n.choose k:ℂ)*R^(n-k)*(L^k) F η:=by
    rw [Module.End.mul_apply,Module.End.mul_apply]
    simp only [LinearMap.smul_apply,Module.End.one_apply,map_smul,Pi.smul_apply,smul_eq_mul]
    have eq:(↑(n.choose k):Module.End ℂ ActualPalmObservable) F=(n.choose k:ℂ) • F:=by
      induction n.choose k with
      | zero=>simp
      | succ a ih=>simp [Nat.cast_succ,add_smul,ih]
    rw [eq,map_smul,Pi.smul_apply,smul_eq_mul]
    ring
  exact he

#print axioms asepFiniteRangeUnnormalizedArrowLinearPower
#print axioms asepFiniteRangeArrowBinomialExpansion
end
end ASEPTwoPin
