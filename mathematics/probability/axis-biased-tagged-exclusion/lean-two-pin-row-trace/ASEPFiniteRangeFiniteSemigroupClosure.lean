import ASEPFiniteRangeCylinderSupClosure
import ASEPActualPalmFiniteSemigroupClosure
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

theorem asepFiniteRangeFiniteSemigroupCylinderClosure (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (t:ℝ) (F:ActualPalmBoundedObservable) (hF:F∈actualPalmCylinderSubmodule):
    asepFiniteRangeBoundedFiniteSemigroup D p hp S t F∈actualPalmCylinderSupClosure:=by
  let B:=asepFiniteRangeBoundedArrow D p hp S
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
    exact actualPalmCylinderSubmodule.le_topologicalClosure (asepFiniteRangeBoundedArrowPowerCylinder D p hp S F hF n)
  have hlim:φ (∑'n:ℕ,(n.factorial:ℂ)⁻¹ • A^n)∈actualPalmCylinderSupClosure:=
    actualPalmCylinderSubmodule.isClosed_topologicalClosure.mem_of_tendsto ht (Filter.Eventually.of_forall he)
  unfold asepFiniteRangeBoundedFiniteSemigroup
  change (Real.exp (-(asepFiniteRangeFiniteArrowRate D p S*t)):ℂ) • φ (NormedSpace.exp ℂ A)∈actualPalmCylinderSupClosure
  rw [NormedSpace.exp_eq_tsum]
  exact actualPalmCylinderSupClosure.smul_mem _ hlim

theorem asepFiniteRangeFiniteSemigroupPreservesClosure (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (t:ℝ) (F:ActualPalmBoundedObservable) (hF:F∈actualPalmCylinderSupClosure):
    asepFiniteRangeBoundedFiniteSemigroup D p hp S t F∈actualPalmCylinderSupClosure:=by
  have hc:IsClosed ((asepFiniteRangeBoundedFiniteSemigroup D p hp S t) ⁻¹'
      (↑actualPalmCylinderSupClosure:Set ActualPalmBoundedObservable)):=
    actualPalmCylinderSubmodule.isClosed_topologicalClosure.preimage (asepFiniteRangeBoundedFiniteSemigroup D p hp S t).continuous
  have hsub:(↑actualPalmCylinderSubmodule:Set ActualPalmBoundedObservable)⊆
      (asepFiniteRangeBoundedFiniteSemigroup D p hp S t) ⁻¹' (↑actualPalmCylinderSupClosure:Set ActualPalmBoundedObservable):=
    fun G hG=>asepFiniteRangeFiniteSemigroupCylinderClosure D p hp S t G hG
  exact closure_minimal hsub hc (by simpa only [actualPalmCylinderSupClosure,Submodule.topologicalClosure_coe] using hF)

#print axioms asepFiniteRangeFiniteSemigroupCylinderClosure
#print axioms asepFiniteRangeFiniteSemigroupPreservesClosure
end
end ASEPTwoPin
