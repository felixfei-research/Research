import ASEPActualPalmMarkedFinitePoisson
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmMarkedUnnormalizedArrowLinear (p:Fin 4→ℝ) (S:Fin 4→Finset Site):Module.End ℂ ActualPalmMarkedObservable:=
  actualPalmMarkedGeneratorLinear p S+(actualPalmFiniteArrowRate p S:ℂ) • (1:Module.End ℂ ActualPalmMarkedObservable)

theorem actualPalmMarkedUnnormalizedArrowLinearApply (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:ActualPalmMarkedObservable):
    actualPalmMarkedUnnormalizedArrowLinear p S F=actualPalmMarkedArrowSum p S F:=by
  funext η
  change actualPalmMarkedFiniteGenerator p S F η+(actualPalmFiniteArrowRate p S:ℂ)*F η=_
  unfold actualPalmMarkedFiniteGenerator
  ring

theorem actualPalmMarkedUnnormalizedArrowLinearPower (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:ActualPalmMarkedObservable) (n:ℕ):
    (actualPalmMarkedUnnormalizedArrowLinear p S^n) F=actualPalmMarkedArrowIterate p S F n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [pow_succ',Module.End.mul_apply,ih,actualPalmMarkedUnnormalizedArrowLinearApply,actualPalmMarkedArrowIterate]

theorem actualPalmMarkedArrowBinomialExpansion (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:ActualPalmMarkedObservable) (n:ℕ) (η:ActualPalmMarkedState):
    actualPalmMarkedArrowIterate p S F n η=
      ∑k∈Finset.range (n+1),((n.choose k:ℕ):ℂ)*(actualPalmFiniteArrowRate p S:ℂ)^(n-k)*
       (actualPalmMarkedGeneratorLinear p S^k) F η:=by
  let R:ℂ:=(actualPalmFiniteArrowRate p S:ℂ)
  let L:=actualPalmMarkedGeneratorLinear p S
  have hc:Commute L (R • (1:Module.End ℂ ActualPalmMarkedObservable)):=Commute.one_right L |>.smul_right R
  rw [←actualPalmMarkedUnnormalizedArrowLinearPower]
  unfold actualPalmMarkedUnnormalizedArrowLinear
  change ((L+R • (1:Module.End ℂ ActualPalmMarkedObservable))^n) F η=_
  rw [hc.add_pow]
  simp only [LinearMap.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_pow,one_pow,Module.End.mul_apply]
  have he:((L^k)*(R^(n-k) • (1:Module.End ℂ ActualPalmMarkedObservable))*(n.choose k:Module.End ℂ ActualPalmMarkedObservable)) F η=
      (n.choose k:ℂ)*R^(n-k)*(L^k) F η:=by
    rw [Module.End.mul_apply,Module.End.mul_apply]
    simp only [LinearMap.smul_apply,Module.End.one_apply,map_smul,Pi.smul_apply,smul_eq_mul]
    have eq:(↑(n.choose k):Module.End ℂ ActualPalmMarkedObservable) F=(n.choose k:ℂ) • F:=by
      induction n.choose k with
      | zero=>simp
      | succ a ih=>simp [Nat.cast_succ,add_smul,ih]
    rw [eq,map_smul,Pi.smul_apply,smul_eq_mul]
    ring
  exact he

#print axioms actualPalmMarkedUnnormalizedArrowLinearPower
#print axioms actualPalmMarkedArrowBinomialExpansion
end
end ASEPTwoPin
