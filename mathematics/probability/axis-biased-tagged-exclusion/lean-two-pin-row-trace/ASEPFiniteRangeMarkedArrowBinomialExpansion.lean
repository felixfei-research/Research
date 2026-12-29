import ASEPFiniteRangeMarkedLocalGeneratorFactorialSup
import ASEPActualPalmArrowBinomialExpansion
import ASEPFiniteRangeMarkedArrowPoisson
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def asepFiniteRangeMarkedUnnormalizedArrowLinear (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site):Module.End ℂ (ASEPFiniteRangeMarkedObservable D):=
  asepFiniteRangeMarkedLocalGeneratorLinear D p S+(asepFiniteRangeFiniteArrowRate D p S:ℂ) • (1:Module.End ℂ (ASEPFiniteRangeMarkedObservable D))

theorem asepFiniteRangeMarkedUnnormalizedArrowLinearApply (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:ASEPFiniteRangeMarkedObservable D):
    asepFiniteRangeMarkedUnnormalizedArrowLinear D p S F=asepFiniteRangeMarkedArrowSum D p S F:=by
  funext η
  change asepFiniteRangeMarkedLocalGenerator D p S F η+(asepFiniteRangeFiniteArrowRate D p S:ℂ)*F η=_
  unfold asepFiniteRangeMarkedLocalGenerator
  ring

theorem asepFiniteRangeMarkedUnnormalizedArrowLinearPower (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:ASEPFiniteRangeMarkedObservable D) (n:ℕ):
    (asepFiniteRangeMarkedUnnormalizedArrowLinear D p S^n) F=asepFiniteRangeMarkedArrowIterate D p S F n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [pow_succ',Module.End.mul_apply,ih,asepFiniteRangeMarkedUnnormalizedArrowLinearApply,asepFiniteRangeMarkedArrowIterate]

theorem asepFiniteRangeMarkedArrowBinomialExpansion (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:ASEPFiniteRangeMarkedObservable D) (n:ℕ) (η:ASEPFiniteRangeMarkedState D):
    asepFiniteRangeMarkedArrowIterate D p S F n η=
      ∑k∈Finset.range (n+1),((n.choose k:ℕ):ℂ)*(asepFiniteRangeFiniteArrowRate D p S:ℂ)^(n-k)*
       (asepFiniteRangeMarkedLocalGeneratorLinear D p S^k) F η:=by
  let R:ℂ:=(asepFiniteRangeFiniteArrowRate D p S:ℂ)
  let L:=asepFiniteRangeMarkedLocalGeneratorLinear D p S
  have hc:Commute L (R • (1:Module.End ℂ (ASEPFiniteRangeMarkedObservable D))):=Commute.one_right L |>.smul_right R
  rw [←asepFiniteRangeMarkedUnnormalizedArrowLinearPower]
  unfold asepFiniteRangeMarkedUnnormalizedArrowLinear
  change ((L+R • (1:Module.End ℂ (ASEPFiniteRangeMarkedObservable D)))^n) F η=_
  rw [hc.add_pow]
  simp only [LinearMap.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_pow,one_pow,Module.End.mul_apply]
  have he:((L^k)*(R^(n-k) • (1:Module.End ℂ (ASEPFiniteRangeMarkedObservable D)))*(n.choose k:Module.End ℂ (ASEPFiniteRangeMarkedObservable D))) F η=
      (n.choose k:ℂ)*R^(n-k)*(L^k) F η:=by
    rw [Module.End.mul_apply,Module.End.mul_apply]
    simp only [LinearMap.smul_apply,Module.End.one_apply,map_smul,Pi.smul_apply,smul_eq_mul]
    have eq:(↑(n.choose k):Module.End ℂ (ASEPFiniteRangeMarkedObservable D)) F=(n.choose k:ℂ) • F:=by
      induction n.choose k with
      | zero=>simp
      | succ a ih=>simp [Nat.cast_succ,add_smul,ih]
    rw [eq,map_smul,Pi.smul_apply,smul_eq_mul]
    ring
  exact he

#print axioms asepFiniteRangeMarkedUnnormalizedArrowLinearPower
#print axioms asepFiniteRangeMarkedArrowBinomialExpansion
end
end ASEPTwoPin
