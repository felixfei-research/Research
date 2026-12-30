import ASEP1DDiffusiveMeanBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2800000
theorem ambientShiftedEndpoint_sublinear (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (U M J:ℕ→LineL2 ρ hρ hρ1) (J₀:LineL2 ρ hρ hρ1)
    (W:ℕ→LineJumpL2 ρ hρ hρ1 S) (w:LineJumpL2 ρ hρ hρ1 S)
    (F:ℕ→ℕ→LineCylinderSpace) (d:Lp ℝ 1 (palmMeasure ρ hρ hρ1))
    (hM:Tendsto M atTop (𝓝 0))
    (hJ:∀v,Tendsto (fun n=>inner ℝ v (J n)) atTop (𝓝 (inner ℝ v J₀)))
    (hW:∀v,Tendsto (fun n=>inner ℝ v (W n)) atTop (𝓝 (inner ℝ v w)))
    (hG:∀n,(U n,M n-(J n-orderRerootHilbert ρ hρ hρ1 (-1) (J n)))∈
      (lineGeneratorGraph false S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure)
    (hF:∀n,Tendsto (fun k=>lineCylinderToLp ρ hρ hρ1 (F n k)) atTop (𝓝 (U n)))
    (hF':∀n,Tendsto (fun k=>lineJumpVector false ρ hρ hρ1 S hS p L hZ (F n k)) atTop (𝓝 (W n)))
    (hD:∀f:(ℤ→Bool)→ℝ,Measurable f→∀C:ℝ,(∀η,|f η|≤C)→
        Tendsto (fun n=>∫η,f η*(orderRerootHilbert ρ hρ hρ1 1 (U n)-U n) η∂palmMeasure ρ hρ hρ1) atTop (𝓝 (∫η,f η*d η∂palmMeasure ρ hρ hρ1))):
    ∃χ:NNReal→LinePathL2 S ρ hρ hρ1 p hp,
      (∀T a,Tendsto (fun n=>inner ℝ a
        (lineObservedPullback false S hS ρ hρ hρ1 p hp hpos T (U n)-
          lineObservedPullback false S hS ρ hρ hρ1 p hp hpos 0 (U n))) atTop (𝓝 (inner ℝ a (χ T))))∧
      Tendsto (fun T:NNReal=>(∫a,|χ T a|∂pathLaw S ρ hρ hρ1 p hp)/Real.sqrt (T:ℝ)) atTop (𝓝 0):=by
  have H(T:NNReal):=ambientShiftedEndpointAverage ρ hρ hρ1 S hS p hp hpos L hL hZ T U M J J₀ W w F hM hJ hW hG hF hF'
  choose χ hχ hAvg using H
  refine ⟨fun T=>χ T 0,?_,?_⟩
  · intro T a
    simpa only [orderRerootHilbert_zero] using hχ T 0 a
  · let μ:=pathLaw S ρ hρ hρ1 p hp
    let A:=fun n=>‖ambientArrowAverageOnLp ρ hρ hρ1 S n w‖
    let B:=fun n=>∫η,palmPosMax ρ hρ hρ1 d n η∂palmMeasure ρ hρ hρ1
    have hA:Tendsto A atTop (𝓝 0):=by
      simpa only [norm_zero] using (ambientArrowAverageOnLp_tendstoZero ρ hρ hρ1 S w).norm
    have hd:=weakAdjacentGradient_zeroMean ρ hρ hρ1 U d hD
    have hB:Tendsto (fun n=>B n/(n:ℝ)) atTop (𝓝 0):=palmSpatialL1Max_scaledLimit ρ hρ hρ1 d hd true
    apply diffusiveMeanBound_limit A B (2*‖J₀‖) (by positivity) hA hB (fun T=>∫a,|χ T 0 a|∂μ) (fun T=>integral_nonneg fun _=>abs_nonneg _)
    intro T n
    have hTel:=ambientWeakShiftTelescope ρ hρ hρ1 S hS p hp hpos T U d (χ T) hD (hχ T)
    have E:=ambientEndpointMeanEstimate ρ hρ hρ1 S hS p hp hpos T d (χ T) hTel n
    have hE:=hAvg T n
    push_cast at E
    exact E.trans (add_le_add_right hE _)
#print axioms ambientShiftedEndpoint_sublinear
end
end ASEP1D
