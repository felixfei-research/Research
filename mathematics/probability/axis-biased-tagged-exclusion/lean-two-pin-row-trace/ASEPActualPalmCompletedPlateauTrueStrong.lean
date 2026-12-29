import ASEPActualPalmFullArrowRestrictionStrong
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualPalmCompletedPlateauTrueStrong (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (χ1 χ2:ℝ→ℝ) (hc1:ContinuousAt χ1 0) (hc2:ContinuousAt χ2 0) (hz1:χ1 0=1) (hz2:χ2 0=1)
    (hm1:Measurable χ1) (hm2:Measurable χ2)
    (M1 M2:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (A:ℝ) (hA:0<A) (hstop:∀t≥A,χ2 t=0) (γ c C:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (hhigh:∀n,C*actualVacancyCutoffDelta γ c n≤r n):
    let q:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
    let hq:=fun i n=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n
    let hb:=fun i n=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n
    ∃R:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos→L[ℂ] ActualGlobalReferenceArrowL2,
    ∃N:ℕ→ℕ,∃J:ℕ→actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos→L[ℂ] (actualPalmCylinderGraph ρ p).topologicalClosure,
      (∀a:GlobalCloudL2×GlobalCloudL2,∀ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure,
        R ⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a ha⟩=
        actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy a ha)∧
      (∀i a ha n hn,actualCloudDegreeLpRestriction (J i ⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a ha⟩).1.1 n=
        actualFixedCutoffLp n hn (q i n) (hq _ _) (hb _ _) a.1)∧
      (∀i u,actualDegreeAtMost (N i) (J i u).1.1)∧(∀i u,(J i u).1.1 ∅=0)∧
      (∀i u,‖actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy (J i u)‖≤‖R u‖)∧
      (∀u,Tendsto (fun i=>actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy (J i u)) atTop (𝓝 (R u)))∧
      ∀u,Tendsto (fun i=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (J i u)) atTop (𝓝 u.1):=by
  intro q hq hb
  obtain ⟨R,N,J,hR,hJ,hD,h0,hCon,hlim,hbulk⟩:=actualPalmCompletedPlateauBulkStrong ρ hρ hρ1 p hp hpos hx hy χ1 χ2 hc1 hc2 hz1 hz2 hm1 hm2 hb1 hb2 A hA hstop γ c C hγ hc hC
  refine ⟨R,N,J,hR,hJ,hD,h0,hCon,hlim,fun u=>?_⟩
  apply actualPalmFullArrowRestrictionStrong _ _ (hbulk u)
  intro k
  exact actualPalmCompletedPlateauTagStrong ρ hρ hρ1 p hp hpos hx hy χ1 χ2 hc1 hc2 hm1 hm2 M1 M2 hM1 hM2 hLip1 hLip2 hz1 hz2 hb1 hb2 γ c C hγ hγ1 hc hC r hr hrtail hhigh J hJ k u

#print axioms actualPalmCompletedPlateauTrueStrong
end
end ASEPTwoPin
