import ASEPFiniteRangeActualMatchedResidualStrong
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem asepFiniteRangeReferenceCorrectorGeneratorStrong (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (q:Fin 4→ℝ) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity q i≠0) (v:GlobalCloudL2)
    (hV:Tendsto (fun n=>let a:=asepFiniteRangeReferenceCorrectorActualPair D hD ρ hρ hρ1 p hp hpos q k n;
      asepFiniteRangeDriftCloud ρ D p k+a.1.2-(actualPalmCorrectorGridMass n:ℂ) • a.1.1) atTop (𝓝 v)):
    Tendsto (fun n=>(asepFiniteRangeReferenceCorrectorActualPair D hD ρ hρ hρ1 p hp hpos q k n).1.2) atTop
      (𝓝 (v-asepFiniteRangeDriftCloud ρ D p k)):=by
  let a:=fun n=>asepFiniteRangeReferenceCorrectorActualPair D hD ρ hρ hρ1 p hp hpos q k n
  let f:=asepFiniteRangeDriftCloud ρ D p k
  have H:=actualPalmTaggedCorrectorGridMassDriftVanishes ρ hρ q k hv
  have H':Tendsto (fun n=>(actualPalmCorrectorGridMass n:ℂ) • (a n).1.1) atTop (𝓝 0):=by
    apply H.congr
    intro n
    rw [asepFiniteRangeReferenceCorrectorActualFirst D hD ρ hρ hρ1 p hp hpos q k n]
  have J:Tendsto (fun n=>(f+(a n).1.2-(actualPalmCorrectorGridMass n:ℂ) • (a n).1.1)+
      (actualPalmCorrectorGridMass n:ℂ) • (a n).1.1-f) atTop (𝓝 (v-f)):=by
    simpa only [add_zero] using (hV.add H').sub (tendsto_const_nhds (x:=f))
  apply J.congr
  intro n
  abel

#print axioms asepFiniteRangeReferenceCorrectorGeneratorStrong
end
end ASEPTwoPin
