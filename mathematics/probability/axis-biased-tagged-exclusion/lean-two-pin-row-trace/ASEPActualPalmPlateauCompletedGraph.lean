import ASEPActualPalmEnergyPlateauExtraction
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualPalmFiniteDegreeGraphLift (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (N:ℕ):
    ∃J:actualPalmDegreeAtMostSubmodule N→L[ℂ] (actualPalmCylinderGraph ρ p).topologicalClosure,
      ∀f,(J f).1.1=f.1:=by
  let K:=actualPalmDegreeAtMostSubmodule N
  let L:=actualPalmFiniteDegreeGeneratorCLM ρ hρ hρ1 p hp hpos N K (fun f=>(actualPalmDegreeAtMostSubmoduleMem _ _).mp f.2)
  let T:K→L[ℂ] (GlobalCloudL2×GlobalCloudL2):=(K.subtype.mkContinuous 1 (fun x=>by simp)).prod L
  have hT:∀f:K,T f∈(actualPalmCylinderGraph ρ p).topologicalClosure:=fun f=>
    actualPalmDegreeGraphClosedSubset ρ p N (actualPalmFiniteDegreeGeneratorCLMGraph ρ hρ hρ1 p hp hpos N K _ f)
  exact ⟨T.codRestrict _ hT,fun _=>rfl⟩

theorem actualPalmPlateauCompletedGraphLift (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (A:ℝ) (hA:0<A) (hstop:∀t≥A,χ2 t=0) (γ c C R:ℝ) (hγ:0<γ) (hc:0<c) (hC:0<C) (hR:0<R):
    let q:=fun n=>actualCutoffTorusSymbol χ1 χ2 γ c C R n
    let hq:=fun n=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
    let hb:=fun n=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
    ∃N:ℕ,∃J:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos→L[ℂ] (actualPalmCylinderGraph ρ p).topologicalClosure,
      (∀a:GlobalCloudL2×GlobalCloudL2,∀ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure,∀n:ℕ,∀hn:0<n,
        actualCloudDegreeLpRestriction (J ⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a ha⟩).1.1 n=
        actualFixedCutoffLp n hn (q n) (hq _) (hb _) a.1)∧
      (∀u,actualDegreeAtMost N (J u).1.1)∧(∀u,(J u).1.1 ∅=0):=by
  intro q hq hb
  obtain ⟨N,S,hS,hD,h0⟩:=actualPalmEnergyPlateauCutoffExtension ρ hρ hρ1 p hp hpos hx hy χ1 χ2 hm1 hm2 hb1 hb2 A hA hstop γ c C R hγ hc hC hR
  obtain ⟨L,hL⟩:=actualPalmFiniteDegreeGraphLift ρ hρ hρ1 p hp hpos N
  let T:=S.codRestrict (actualPalmDegreeAtMostSubmodule N) (fun f=>(actualPalmDegreeAtMostSubmoduleMem _ _).mpr (hD f))
  let J:=L.comp T
  have he:∀u,(J u).1.1=S u:=fun u=>hL (T u)
  exact ⟨N,J,fun a ha n hn=>by rw [he];exact hS a ha n hn,fun u=>by rw [he];exact hD u,fun u=>by rw [he];exact h0 u⟩

#print axioms actualPalmFiniteDegreeGraphLift
#print axioms actualPalmPlateauCompletedGraphLift
end
end ASEPTwoPin
