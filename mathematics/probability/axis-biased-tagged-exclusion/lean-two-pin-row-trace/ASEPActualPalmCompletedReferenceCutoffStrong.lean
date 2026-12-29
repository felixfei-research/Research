import ASEPActualPalmPlateauReferenceStrong
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualPalmCompletedReferenceCutoffStrong (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (χ1 χ2:ℝ→ℝ) (hc1:ContinuousAt χ1 0) (hc2:ContinuousAt χ2 0) (hz1:χ1 0=1) (hz2:χ2 0=1)
    (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (A:ℝ) (hA:0<A) (hstop:∀t≥A,χ2 t=0) (γ c C:ℝ) (hγ:0<γ) (hc:0<c) (hC:0<C):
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
      ∀u,Tendsto (fun i=>actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy (J i u)) atTop (𝓝 (R u)):=by
  intro q hq hb
  obtain ⟨R,hR⟩:=actualPalmGlobalReferenceEnergyCompletion ρ hρ hρ1 p hp hpos hx hy
  choose N J hJ hD h0 using fun i:ℕ=>actualPalmPlateauCompletedGraphLift ρ hρ hρ1 p hp hpos hx hy χ1 χ2 hm1 hm2 hb1 hb2
    A hA hstop γ c C ((i+1:ℕ):ℝ) hγ hc hC (by positivity)
  have hCon:=fun i=>actualPalmPlateauReferenceContractionCompleted ρ hρ hρ1 p hp hpos hx hy (q i) (hq i) (hb i) R hR (J i) (hJ i)
  refine ⟨R,N,J,hR,hJ,hD,h0,hCon,?_⟩
  let T:=fun i=> (actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy).comp (J i)
  apply actualEnergyExtensionStrongDensity (actualPalmArrowGradientLinear ρ hρ hρ1 p hp hpos) R T hCon
  intro a
  let v:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos:=⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a.1 a.2,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a.1 a.2⟩
  change Tendsto (fun i=>actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy (J i v).1 (J i v).2) atTop (𝓝 (R v))
  rw [hR]
  apply actualPalmPlateauReferenceStrongOnGraph ρ hρ hρ1 p hp hpos hx hy q hq hb _ a.1 a.2 (fun i=>(J i v).1) (fun i=>(J i v).2)
  · exact fun i n hn=>hJ i a.1 a.2 n hn
  · intro n
    filter_upwards [actualCutoffTorusSymbol_tendsto_ae χ1 χ2 hc1 hc2 hz1 hz2 γ c C n] with z hz
    exact hz.comp (tendsto_add_atTop_nat 1)

#print axioms actualPalmCompletedReferenceCutoffStrong
end
end ASEPTwoPin
