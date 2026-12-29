import ASEPActualPalmEnergyFiniteCutoffExtraction
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualPalmEnergyPlateauCutoffExtension (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (A:ℝ) (hA:0<A) (hstop:∀t≥A,χ2 t=0) (γ c C R:ℝ) (hγ:0<γ) (hc:0<c) (hC:0<C) (hR:0<R):
    let q:=fun n=>actualCutoffTorusSymbol χ1 χ2 γ c C R n
    let hq:=fun n=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
    let hb:=fun n=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
    ∃N:ℕ,∃S:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos→L[ℂ] GlobalCloudL2,
      (∀a:GlobalCloudL2×GlobalCloudL2,∀ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure,∀n:ℕ,∀hn:0<n,
        actualCloudDegreeLpRestriction (S ⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a ha⟩) n=
        actualFixedCutoffLp n hn (q n) (hq _) (hb _) a.1)∧
      (∀u,actualDegreeAtMost N (S u))∧(∀u,S u ∅=0):=by
  intro q hq hb
  obtain ⟨N,δ,hδ,h⟩:=actualCutoffFiniteGapSupport χ1 χ2 A hA hstop γ c C R hγ hc hC hR
  have hgap:∀n z,0<n→physicalMomentumRadius z<δ→q n z=0:=by
    intro n z hn hz
    by_contra he
    exact (not_lt_of_ge hz.le) (h n z hn he).2
  obtain ⟨S,hS,hD,h0⟩:=actualPalmEnergyFiniteGappedCutoff ρ hρ hρ1 p hp hpos hx hy N q hq hb δ hδ hgap
  refine ⟨N,S,?_,hD,h0⟩
  intro a ha n hn
  rw [hS,actualFiniteHomogeneousTestSumDegree _ _ (fun k=>actualFixedCutoffLpHomogeneous _ _ _ _ _ _) n]
  by_cases hN:n≤N
  · have hnN:n-1<N:=by omega
    have hmem:n∈(Finset.range N).image Nat.succ:=by
      exact Finset.mem_image.mpr ⟨n-1,Finset.mem_range.mpr hnN,by omega⟩
    rw [if_pos hmem]
    have he:n-1+1=n:=by omega
    simp only [he]
  · have hmem:n∉(Finset.range N).image Nat.succ:=by
      intro he
      obtain ⟨k,hk,hk'⟩:=Finset.mem_image.mp he
      have:=Finset.mem_range.mp hk;omega
    rw [if_neg hmem]
    have hzero:∀z,q n z=0:=by
      intro z
      by_contra he
      exact hN (h n z hn he).1.le
    apply lp.ext;funext B
    change (0:GlobalCloudL2) B=actualPhysicalBoundedMultiplier n hn (q n) (hq n) (hb n) a.1 (actualReferenceVecL2 a.1) B
    rw [actualPhysicalBoundedMultiplierZero n hn _ _ _ hzero]
    simp

#print axioms actualPalmEnergyPlateauCutoffExtension
end
end ASEPTwoPin
