import ASEPActualPalmCylinderSupClosure
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

theorem actualPalmFiniteSemigroupCylinderClosure (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (t:ℝ) (F:ActualPalmBoundedObservable) (hF:F∈actualPalmCylinderSubmodule):
    actualPalmBoundedFiniteSemigroup p hp S t F∈actualPalmCylinderSupClosure:=by
  let B:=actualPalmBoundedArrow p hp S
  let A:=(t:ℂ) • B
  let E:=ActualPalmBoundedObservable
  let φ: (E→L[ℂ]E)→L[ℂ]E := (ContinuousLinearMap.apply ℂ E) F
  have hs:Summable (fun n:ℕ=>(n.factorial:ℂ)⁻¹ • A^n):=by
    convert NormedSpace.expSeries_summable (𝕂:=ℂ) (𝔸:=E→L[ℂ]E) A using 1
    funext n
    simp [NormedSpace.expSeries]
  have ht:=φ.continuous.continuousAt.tendsto.comp hs.hasSum.tendsto_sum_nat
  have he:∀N:ℕ,φ (∑n∈Finset.range N,(n.factorial:ℂ)⁻¹ • A^n)∈actualPalmCylinderSupClosure:=by
    intro N
    rw [map_sum]
    apply actualPalmCylinderSupClosure.sum_mem
    intro n hn
    rw [map_smul]
    apply actualPalmCylinderSupClosure.smul_mem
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
    apply actualPalmCylinderSupClosure.smul_mem
    exact actualPalmCylinderSubmodule.le_topologicalClosure (actualPalmBoundedArrowPowerCylinder p hp S F hF n)
  have hlim:φ (∑'n:ℕ,(n.factorial:ℂ)⁻¹ • A^n)∈actualPalmCylinderSupClosure:=
    actualPalmCylinderSubmodule.isClosed_topologicalClosure.mem_of_tendsto ht (Filter.Eventually.of_forall he)
  unfold actualPalmBoundedFiniteSemigroup
  change (Real.exp (-(actualPalmFiniteArrowRate p S*t)):ℂ) • φ (NormedSpace.exp ℂ A)∈actualPalmCylinderSupClosure
  rw [NormedSpace.exp_eq_tsum]
  exact actualPalmCylinderSupClosure.smul_mem _ hlim

theorem actualPalmFiniteSemigroupPreservesClosure (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (t:ℝ) (F:ActualPalmBoundedObservable) (hF:F∈actualPalmCylinderSupClosure):
    actualPalmBoundedFiniteSemigroup p hp S t F∈actualPalmCylinderSupClosure:=by
  have hc:IsClosed ((actualPalmBoundedFiniteSemigroup p hp S t) ⁻¹'
      (↑actualPalmCylinderSupClosure:Set ActualPalmBoundedObservable)):=
    actualPalmCylinderSubmodule.isClosed_topologicalClosure.preimage (actualPalmBoundedFiniteSemigroup p hp S t).continuous
  have hsub:(↑actualPalmCylinderSubmodule:Set ActualPalmBoundedObservable)⊆
      (actualPalmBoundedFiniteSemigroup p hp S t) ⁻¹' (↑actualPalmCylinderSupClosure:Set ActualPalmBoundedObservable):=
    fun G hG=>actualPalmFiniteSemigroupCylinderClosure p hp S t G hG
  exact closure_minimal hsub hc (by simpa only [actualPalmCylinderSupClosure,Submodule.topologicalClosure_coe] using hF)

#print axioms actualPalmFiniteSemigroupCylinderClosure
#print axioms actualPalmFiniteSemigroupPreservesClosure
end
end ASEPTwoPin
