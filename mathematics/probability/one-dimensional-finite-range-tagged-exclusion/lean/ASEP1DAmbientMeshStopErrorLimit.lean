import ASEP1DAmbientMeshStopIntegral
import ASEP1DGenericPositiveError
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
def centralGapGoodSet (a K:ℕ):Set (ℤ→Bool):={η|a≤gapSequence η 0∧gapSequence η 0<K}
theorem centralGapGoodSet_measurable (a K:ℕ):MeasurableSet (centralGapGoodSet a K):=by
  exact ((measurable_pi_apply (0:ℤ)).comp gapSequence_measurable) (measurableSet_Ici.inter measurableSet_Iio)
theorem centralGap_meshStopGenerator_errorAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (a K:ℕ) (T:NNReal) (G:(ℤ→Bool)→ℝ) (hG:Measurable G) (M c:ℝ) (hM:0≤M) (hc:0≤c)
    (hB:∀η,|G η|≤M) (hD:∀η,labTwoSided η→η∈centralGapGoodSet a K→G η≤ -c):
    ∀ᵐω∂pathLaw S ρ hρ hρ1 p hp,∀ᶠn:ℕ in atTop,
      (∫v in 0..(ambientMeshStopTime S (centralGapGoodSet a K) T n ω:ℝ),G (actualAmbientOrderEnvAdapted S v.toNNReal ω))+
        c*(ambientMeshStopTime S (centralGapGoodSet a K) T n ω:ℝ)≤(M+c)*(rankMeshWidth 0 T n:ℝ):=by
  filter_upwards [actualAmbientGap_locallyRegAE S hS ρ hρ hρ1 p hp,actualAmbientGapAdapted_exactAllAE S hS ρ hρ hρ1 p hp,actualAmbientOrderEnv_twoSidedAE S hS ρ hρ hρ1 p hp] with ω hr he hTwo
  let f:=fun t=>actualAmbientGapAdapted S t ω 0
  let P:=fun n:ℕ=>a≤n∧n<K
  have hL:∀v:NNReal,0<v→∃b,leftConstantAt f v b:=by
    intro t ht
    obtain ⟨l,hl,hh⟩:=(hr 0).1 t ht
    refine ⟨ambientGapBefore S ω t 0,l,hl,fun v hv hvt=>?_⟩
    unfold f
    rw [he v 0]
    exact hh v hv hvt
  have hR:∀v:NNReal,∃r:NNReal,v<r∧∀w:NNReal,v≤w→w<r→f w=f v:=by
    intro t
    obtain ⟨r,hr',hh⟩:=(hr 0).2 t
    refine ⟨r,hr',fun w hw hwr=>?_⟩
    unfold f;rw [he w 0,he t 0]
    exact hh w hw hwr
  have hg:Measurable (fun v:ℝ=>G (actualAmbientOrderEnvAdapted S v.toNNReal ω)):=hG.comp (ambientState_realTimeMeasurable S ω)
  have hgD:∀v:ℝ,0≤v→v≤T→P (f v.toNNReal)→G (actualAmbientOrderEnvAdapted S v.toNNReal ω)≤ -c:=by
    intro v hv hvt hF
    exact hD _ (hTwo _) hF
  exact meshStop_generatorBound_eventually f P T hL hR _ hg M c hM hc (fun v=>hB _) hgD
#print axioms centralGapGoodSet_measurable
#print axioms centralGap_meshStopGenerator_errorAE
end
end ASEP1D
