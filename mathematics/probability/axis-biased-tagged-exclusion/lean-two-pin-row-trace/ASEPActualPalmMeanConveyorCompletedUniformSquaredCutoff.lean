import ASEPActualPalmRPCompletedUniformSquaredCutoff
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmMeanConveyorCompletedUniformSquaredCutoff (ρ c γ C:ℝ) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (hC:0<C) (hC1:C≤1)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hz1:χ1 0=1) (hz2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (f:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure)
    (r:ActualGlobalReferenceArrowL2) (hr:Tendsto (fun i=>actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy (f i)) atTop (𝓝 r))
:
    let P:=fun i n:ℕ=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
    let F:=fun i n=>actualDegreeCutoffPack n (P i n) (actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n) (actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n)
    let u:=fun j n=>actualCloudDegreeLpRestriction (f j).1.1 n
    ActualDoubleUniformCutoffVanishing (fun i j m=>(actualOrdinaryTranslationSkewPair (actualPalmSiteEquiv .verticalForward)
      (F i (m+1) (F i (m+1) (u j (m+1)))) (u j (m+1))).re):=by
  intro P F u
  have H:=actualPalmRPCompletedUniformSquaredCutoff ρ c γ C hc hγ hγ1 hC hC1 hρ hρ1 p hp hpos hx hy χ1 χ2 h1 h2 hm1 hm2 hz1 hz2 hb1 hb2 f r hr
  apply actualDoubleUniformCutoffOfEq _ _ _ (actualDoubleUniformCutoffScale (-1) _ H)
  intro i j m
  dsimp only
  rw [actualPalmMeanConveyorCutoffPackExact]
  simp [u,F,P]

#print axioms actualPalmMeanConveyorCompletedUniformSquaredCutoff
end
end ASEPTwoPin
