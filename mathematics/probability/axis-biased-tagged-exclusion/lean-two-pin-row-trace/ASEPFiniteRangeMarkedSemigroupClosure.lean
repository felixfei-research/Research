import ASEPFiniteRangeMarkedSupClosure
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

theorem asepFiniteRangeMarkedFiniteSemigroupCylinderClosure (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (t:ℝ) (F:ASEPFiniteRangeMarkedBoundedObservable D) (hF:F∈(asepFiniteRangeMarkedSubmodule D)):
    asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp S t F∈(asepFiniteRangeMarkedSupClosure D):=by
  let B:=asepFiniteRangeMarkedBoundedArrow D p hp S
  let A:=(t:ℂ) • B
  let E:=ASEPFiniteRangeMarkedBoundedObservable D
  let φ: (E→L[ℂ]E)→L[ℂ]E := (ContinuousLinearMap.apply ℂ E) F
  have hs:Summable (fun n:ℕ=>(n.factorial:ℂ)⁻¹ • A^n):=by
    convert NormedSpace.expSeries_summable (𝕂:=ℂ) (𝔸:=E→L[ℂ]E) A using 1
    funext n
    simp [NormedSpace.expSeries]
  have ht:=φ.continuous.continuousAt.tendsto.comp hs.hasSum.tendsto_sum_nat
  have he:∀N:ℕ,φ (∑n∈Finset.range N,(n.factorial:ℂ)⁻¹ • A^n)∈(asepFiniteRangeMarkedSupClosure D):=by
    intro N
    rw [map_sum]
    apply (asepFiniteRangeMarkedSupClosure D).sum_mem
    intro n hn
    rw [map_smul]
    apply (asepFiniteRangeMarkedSupClosure D).smul_mem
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
    apply (asepFiniteRangeMarkedSupClosure D).smul_mem
    exact (asepFiniteRangeMarkedSubmodule D).le_topologicalClosure (asepFiniteRangeMarkedBoundedArrowPowerCylinder D p hp S F hF n)
  have hlim:φ (∑'n:ℕ,(n.factorial:ℂ)⁻¹ • A^n)∈(asepFiniteRangeMarkedSupClosure D):=
    (asepFiniteRangeMarkedSubmodule D).isClosed_topologicalClosure.mem_of_tendsto ht (Filter.Eventually.of_forall he)
  unfold asepFiniteRangeMarkedBoundedFiniteSemigroup
  change (Real.exp (-(asepFiniteRangeFiniteArrowRate D p S*t)):ℂ) • φ (NormedSpace.exp ℂ A)∈(asepFiniteRangeMarkedSupClosure D)
  rw [NormedSpace.exp_eq_tsum]
  exact (asepFiniteRangeMarkedSupClosure D).smul_mem _ hlim

theorem asepFiniteRangeMarkedFiniteSemigroupPreservesClosure (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (t:ℝ) (F:ASEPFiniteRangeMarkedBoundedObservable D) (hF:F∈(asepFiniteRangeMarkedSupClosure D)):
    asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp S t F∈(asepFiniteRangeMarkedSupClosure D):=by
  have hc:IsClosed ((asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp S t) ⁻¹'
      (↑(asepFiniteRangeMarkedSupClosure D):Set (ASEPFiniteRangeMarkedBoundedObservable D))):=
    (asepFiniteRangeMarkedSubmodule D).isClosed_topologicalClosure.preimage (asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp S t).continuous
  have hsub:(↑(asepFiniteRangeMarkedSubmodule D):Set (ASEPFiniteRangeMarkedBoundedObservable D))⊆
      (asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp S t) ⁻¹' (↑(asepFiniteRangeMarkedSupClosure D):Set (ASEPFiniteRangeMarkedBoundedObservable D)):=
    fun G hG=>asepFiniteRangeMarkedFiniteSemigroupCylinderClosure D p hp S t G hG
  exact closure_minimal hsub hc (by simpa only [asepFiniteRangeMarkedSupClosure,Submodule.topologicalClosure_coe] using hF)

#print axioms asepFiniteRangeMarkedFiniteSemigroupCylinderClosure
#print axioms asepFiniteRangeMarkedFiniteSemigroupPreservesClosure
end
end ASEPTwoPin
