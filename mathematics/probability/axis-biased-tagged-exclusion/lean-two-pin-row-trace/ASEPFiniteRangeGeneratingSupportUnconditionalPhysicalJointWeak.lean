import ASEPFiniteRangeGeneratingSupportUnconditionalPhysicalJointCharacteristicReal
import ASEPGenericTwoAxisBlockWeak
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
theorem asepFiniteRangeGeneratingSupportUnconditionalPhysicalJointWeak (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (hv:∃i,asepFiniteRangeRateMean S p i≠0)
    (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}:Set Site)=⊤):
    let D:=asepFiniteRangeSymmetricCarrier S
    let q:=asepFiniteRangeCarrierRate S p hp hpos
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 q.rate q.nonneg
    let F:=asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q.rate
    ∃u v:ASEPFiniteRangeArrowL2 D,∃A B C:ℝ,
      let U:=asepFiniteRangeRawTagArrowField ρ D q.rate 0+u
      let Z:=asepFiniteRangeRawTagArrowField ρ D q.rate 1+v
      0<A∧0<C∧(∀a b:ℝ,(A*a+B*b)^2+(C*b)^2=‖(a:ℂ)•U+(b:ℂ)•Z‖^2)∧
      (∀m:ℕ,∀w:ℕ→NNReal,(∀i,w i≤1)→∀f:C(Fin m×Fin 2→ℝ,ℂ),∀B0:ℝ,0≤B0→(∀x,‖f x‖≤B0)→
        let T:=fun i=>∑j∈Finset.range i,w j
        Tendsto (fun n:ℝ=>∫z,f (asepScaledBlockIncrement F T m n z) ∂μ) atTop
          (𝓝 (∫x,f x ∂asepFiniteLinearGaussian (asepTwoAxisGaussianBlockMatrix A B C (fun i:Fin m=>w i.val))))) :=by
  intro D q μ F
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 q.rate q.nonneg
  obtain ⟨u,v,hPD,hChar⟩:=asepFiniteRangeGeneratingSupportUnconditionalPhysicalJointCharacteristicReal ρ hρ hρ1 S hS p hp hpos hv hgen
  let U:=asepFiniteRangeRawTagArrowField ρ D q.rate 0+u
  let Z:=asepFiniteRangeRawTagArrowField ρ D q.rate 1+v
  obtain ⟨A,B,C,hA,hC,hGram⟩:=asepGenericTwoAxisGramFactor U Z hPD
  obtain ⟨X,Y,B0,C0,E,u0,v0,hX,hY,hL,hXB,hYC,hXY,hAd,hCad,hBr,hBS,hLin,hComp,hMax,hMean,hMoment,hPD0,hWeak⟩:=
    asepFiniteRangeGeneratingSupportUnconditionalModelFCLTCovarianceData ρ hρ hρ1 S hS p hp hpos hv hgen
  let c:=fun k:Fin 2=>if k=0 then ‖asepFiniteRangeRawTagArrowField ρ D q.rate 0+u0‖^2 else ‖asepFiniteRangeRawTagArrowField ρ D q.rate 1+v0‖^2
  have hc(k:Fin 2):0≤c k:=by unfold c;split <;> positivity
  have hM(k:Fin 2):Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫z,(F k T z)^2 ∂μ)) atTop (𝓝 (c k)):=by
    fin_cases k
    · simpa [c] using hMoment.1
    · simpa [c] using hMoment.2.1
  have hF(k:Fin 2)(t:NNReal):MemLp (F k t) 2 μ:=asepFiniteRangeMarkedCenteredDisplacementL2 D (asepFiniteRangeCarrierNonzero S hS) ρ hρ hρ1 q.rate q.nonneg k t
  have h0(k:Fin 2):∀ᵐz∂μ,F k 0 z=0:=by
    filter_upwards [asepFiniteRangeMarkedCountInitialZeroAE D ρ hρ hρ1 q.rate q.nonneg] with z hz
    unfold F asepFiniteRangeMarkedCenteredAxisDisplacement asepFiniteRangeMarkedAxisDisplacement
    simp [hz]
  refine ⟨u,v,A,B,C,hA,hC,hGram,?_⟩
  intro m w hw f B1 hB1 hf
  exact asepGenericTwoAxisBlockWeak μ F hF h0 c hc hM U Z A B C hGram hChar m w hw f B1 hB1 hf
#print axioms asepFiniteRangeGeneratingSupportUnconditionalPhysicalJointWeak
end
end ASEPTwoPin
