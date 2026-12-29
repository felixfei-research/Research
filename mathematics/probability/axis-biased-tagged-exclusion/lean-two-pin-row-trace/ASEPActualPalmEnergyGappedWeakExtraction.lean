import ASEPActualPalmEnergyGappedExtraction
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualPalmGappedExtractionWeakLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (n:ℕ) (hn:0<n) (q:UnitTorus2→ℝ) (hq:Measurable q) (hb:∀z,0≤q z∧q z≤1)
    (δ:ℝ) (hδ:0<δ) (hgap:∀z:UnitTorus2,physicalMomentumRadius z<δ→q z=0)
    (F:ℕ→GlobalCloudL2×GlobalCloudL2) (hF:∀i,F i∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (u:ActualPalmArrowL2) (hu:u∈actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos)
    (hlim:∀v:ActualPalmArrowL2,Tendsto (fun i=>inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos (F i) (hF i))) atTop (𝓝 (inner ℂ v u))):
    ∃ w:GlobalCloudL2,∀v:GlobalCloudL2,Tendsto (fun i=>inner ℂ v (actualFixedCutoffLp n hn q hq hb (F i).1)) atTop (𝓝 (inner ℂ v w)):=by
  let K:=actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos
  haveI:CompleteSpace K:=(Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨S,hS⟩:=actualPalmEnergyGappedExtractionExtension ρ hρ hρ1 p hp hpos hx hy n hn q hq hb δ hδ hgap
  refine ⟨S ⟨u,hu⟩,fun v=>?_⟩
  let a:=fun i:ℕ=>(⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos (F i) (hF i),actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos (F i) (hF i)⟩:K)
  let u':K:=⟨u,hu⟩
  have h:=hlim ((S.adjoint v:K):ActualPalmArrowL2)
  change Tendsto (fun i=>inner ℂ (S.adjoint v) (a i)) atTop (𝓝 (inner ℂ (S.adjoint v) u')) at h
  have hAdj(w:K):inner ℂ (S.adjoint v) w=inner ℂ v (S w):=by
    rw [←inner_conj_symm,ContinuousLinearMap.adjoint_inner_right,inner_conj_symm]
  simp_rw [hAdj] at h
  exact h.congr' (Eventually.of_forall (fun i=>congrArg (fun z=>inner ℂ v z) (hS (F i) (hF i))))

#print axioms actualPalmGappedExtractionWeakLimit
end
end ASEPTwoPin
