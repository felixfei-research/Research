import ASEPActualPalmMarkedSupClosure
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

theorem actualPalmMarkedFiniteSemigroupCylinderClosure (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (t:ℝ) (F:ActualPalmMarkedBoundedObservable) (hF:F∈actualPalmMarkedSubmodule):
    actualPalmMarkedBoundedFiniteSemigroup p hp S t F∈actualPalmMarkedSupClosure:=by
  let B:=actualPalmMarkedBoundedArrow p hp S
  let A:=(t:ℂ) • B
  let E:=ActualPalmMarkedBoundedObservable
  let φ: (E→L[ℂ]E)→L[ℂ]E := (ContinuousLinearMap.apply ℂ E) F
  have hs:Summable (fun n:ℕ=>(n.factorial:ℂ)⁻¹ • A^n):=by
    convert NormedSpace.expSeries_summable (𝕂:=ℂ) (𝔸:=E→L[ℂ]E) A using 1
    funext n
    simp [NormedSpace.expSeries]
  have ht:=φ.continuous.continuousAt.tendsto.comp hs.hasSum.tendsto_sum_nat
  have he:∀N:ℕ,φ (∑n∈Finset.range N,(n.factorial:ℂ)⁻¹ • A^n)∈actualPalmMarkedSupClosure:=by
    intro N
    rw [map_sum]
    apply actualPalmMarkedSupClosure.sum_mem
    intro n hn
    rw [map_smul]
    apply actualPalmMarkedSupClosure.smul_mem
    have hpower:∀k:ℕ,A^k=(t:ℂ)^k • B^k:=by
      intro k
      induction k with
      | zero=>simp
      | succ k ih=>
        rw [pow_succ,ih,pow_succ,pow_succ]
        ext G η
        change (t:ℂ)^k*(B^k) ((t:ℂ) • B G) η=(t:ℂ)^k*(t:ℂ)*(B^k) (B G) η
        rw [map_smul]
        change (t:ℂ)^k*((t:ℂ)*(B^k) (B G) η)=_
        ring
    rw [hpower,map_smul]
    apply actualPalmMarkedSupClosure.smul_mem
    exact actualPalmMarkedSubmodule.le_topologicalClosure (actualPalmMarkedBoundedArrowPowerCylinder p hp S F hF n)
  have hlim:φ (∑'n:ℕ,(n.factorial:ℂ)⁻¹ • A^n)∈actualPalmMarkedSupClosure:=
    actualPalmMarkedSubmodule.isClosed_topologicalClosure.mem_of_tendsto ht (Filter.Eventually.of_forall he)
  unfold actualPalmMarkedBoundedFiniteSemigroup
  change (Real.exp (-(actualPalmFiniteArrowRate p S*t)):ℂ) • φ (NormedSpace.exp ℂ A)∈actualPalmMarkedSupClosure
  rw [NormedSpace.exp_eq_tsum]
  exact actualPalmMarkedSupClosure.smul_mem _ hlim

theorem actualPalmMarkedFiniteSemigroupPreservesClosure (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (t:ℝ) (F:ActualPalmMarkedBoundedObservable) (hF:F∈actualPalmMarkedSupClosure):
    actualPalmMarkedBoundedFiniteSemigroup p hp S t F∈actualPalmMarkedSupClosure:=by
  have hc:IsClosed ((actualPalmMarkedBoundedFiniteSemigroup p hp S t) ⁻¹'
      (↑actualPalmMarkedSupClosure:Set ActualPalmMarkedBoundedObservable)):=
    actualPalmMarkedSubmodule.isClosed_topologicalClosure.preimage (actualPalmMarkedBoundedFiniteSemigroup p hp S t).continuous
  have hsub:(↑actualPalmMarkedSubmodule:Set ActualPalmMarkedBoundedObservable)⊆
      (actualPalmMarkedBoundedFiniteSemigroup p hp S t) ⁻¹' (↑actualPalmMarkedSupClosure:Set ActualPalmMarkedBoundedObservable):=
    fun G hG=>actualPalmMarkedFiniteSemigroupCylinderClosure p hp S t G hG
  exact closure_minimal hsub hc (by simpa only [actualPalmMarkedSupClosure,Submodule.topologicalClosure_coe] using hF)

#print axioms actualPalmMarkedFiniteSemigroupCylinderClosure
#print axioms actualPalmMarkedFiniteSemigroupPreservesClosure
end
end ASEPTwoPin
