import ASEPFiniteRangeGeneratingSupportUnconditionalModelFCLTCovarianceData
import ASEPFiniteRangeMarkedPhysicalJointCharacteristicRealCovariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
theorem asepFiniteRangeGeneratingSupportUnconditionalPhysicalJointCharacteristicRealCovariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (hv:∃i,asepFiniteRangeRateMean S p i≠0)
    (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}:Set Site)=⊤):
    let D:=asepFiniteRangeSymmetricCarrier S
    let q:=asepFiniteRangeCarrierRate S p hp hpos
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 q.rate q.nonneg
    let F:=asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q.rate 0
    let G:=asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q.rate 1
    ∃u v:ASEPFiniteRangeArrowL2 D,
      let U:=asepFiniteRangeRawTagArrowField ρ D q.rate 0+u
      let Z:=asepFiniteRangeRawTagArrowField ρ D q.rate 1+v
      (∀a b:ℝ,a≠0∨b≠0→0<a^2*‖U‖^2+2*a*b*(inner ℂ U Z).re+b^2*‖Z‖^2)∧
      (Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(F T a)^2 ∂μ)) atTop (𝓝 (‖U‖^2))∧
       Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(G T a)^2 ∂μ)) atTop (𝓝 (‖Z‖^2))∧
       Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,F T a*G T a ∂μ)) atTop (𝓝 (inner ℂ U Z).re))∧
      (∀m:ℕ,∀a b:ℕ→ℝ,∀w:ℕ→NNReal,(∀i,w i≤1)→
        let T:=fun i=>∑j∈Finset.range i,w j
        Tendsto (fun n:ℝ=>∫z,asepCharacteristicPhase (n⁻¹*(∑i∈Finset.range m,
          (a i*(F ((n^2).toNNReal*T (i+1)) z-F ((n^2).toNNReal*T i) z)+
           b i*(G ((n^2).toNNReal*T (i+1)) z-G ((n^2).toNNReal*T i) z)))) ∂μ) atTop
          (𝓝 (Real.exp (-(∑i∈Finset.range m,(w i:ℝ)*‖(a i:ℂ)•U+(b i:ℂ)•Z‖^2)/2):ℂ))) :=by
  let R0:=1+|asepFiniteRangeRateMean S p 0|+|asepFiniteRangeRateMean S p 1|
  have hR0:∀k,|asepFiniteRangeRateMean S p k|/2<R0:=by
    intro k
    fin_cases k
    · change |asepFiniteRangeRateMean S p 0|/2<R0
      unfold R0
      linarith [abs_nonneg (asepFiniteRangeRateMean S p 0),abs_nonneg (asepFiniteRangeRateMean S p 1)]
    · change |asepFiniteRangeRateMean S p 1|/2<R0
      unfold R0
      linarith [abs_nonneg (asepFiniteRangeRateMean S p 0),abs_nonneg (asepFiniteRangeRateMean S p 1)]
  obtain ⟨C,hC,hsector⟩:=asepFiniteRangeCarrierMatchedSectorClosed ρ hρ hρ1 S hS p hp hpos R0 hR0
  obtain ⟨K,hK,hform⟩:=asepFiniteRangeCarrierMatchedFormClosed ρ hρ hρ1 S hS p hp hpos hgen R0 hR0
  obtain ⟨i,j,hi,hj,hd⟩:=asepFiniteRangeGeneratingSupportSpanning S hS p hp hpos hgen
  intro D q
  have hR:∀k,|asepFiniteRangeRateMean D q.rate k|/2<R0:=by
    intro k
    rw [asepFiniteRangeCarrierMean S p hp hpos k]
    exact hR0 k
  have hv':∃i,asepFiniteRangeRateMean D q.rate i≠0:=by
    obtain ⟨i,hi⟩:=hv
    exact ⟨i,by rw [asepFiniteRangeCarrierMean S p hp hpos i];exact hi⟩
  let I:{z:Site // z∈D}:=⟨i.val,asepFiniteRangeCarrierSubset S i.property⟩
  let J:{z:Site // z∈D}:=⟨j.val,asepFiniteRangeCarrierSubset S j.property⟩
  have hI:0<q.rate I.val:=by
    rw [asepFiniteRangeCarrierOriginalRate S p hp hpos i.val i.property]
    exact hi
  have hJ:0<q.rate J.val:=by
    rw [asepFiniteRangeCarrierOriginalRate S p hp hpos j.val j.property]
    exact hj
  exact asepFiniteRangeActualMarkedPhysicalJointCharacteristicRealCovariance ρ hρ hρ1 D
    (asepFiniteRangeCarrierNonzero S hS) (asepFiniteRangeCarrierUnit S) (asepFiniteRangeCarrierSymmetric S)
    q R0 hR K C hK hC hform hsector hv' I J hI hJ hd
#print axioms asepFiniteRangeGeneratingSupportUnconditionalPhysicalJointCharacteristicRealCovariance
end
end ASEPTwoPin
