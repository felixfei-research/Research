import ASEP1DRankCorrectedLimitBracketSubseq
import ASEP1DRankCorrectedCylinderBracketMartingale
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem rankCompletedBracket_path (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:ℕ→LineCylinderSpace)
    (R:ℕ→ℤ) (hR:∀n,0≤R n∧orderPhysicalSupport (R n) (F n).1)
    (Q:Lp ℝ 1 (palmMeasure ρ hρ hρ1))
    (hQ:Tendsto (fun n=>rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp (R n) L (hR n).1 hL hZ (F n) (hR n).2) atTop (𝓝 Q)):
    ∃B:NNReal→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ,
      let μ:=pathLaw S ρ hρ hρ1 p hp
      Measurable (fun z:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×NNReal=>B z.2 z.1)∧
      (∀t,@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) (B t))∧
      (∀ᵐa∂μ,(∀t,B t a=lineL1TimeIntegral true S Q t a)∧B 0 a=0∧Continuous (fun t=>B t a)∧Monotone (fun t=>B t a)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let G:=fun n=>rankCorrectedLineCylinder S hS p hp (R n) L (hR n).1 hL hZ (F n) (hR n).2
  obtain ⟨r,hr,hU⟩:=rankCorrectedLimitBracket_subseq S hS ρ hρ hρ1 p hp hpos L hL hZ F R hR Q hQ
  let B:=fun t=>actualPalmPointwiseRealLimit (fun n=>markedLineCylinderAdaptedIntegral S (G (r n)) t)
  have hB:∀t,@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) (B t):=by
    intro t
    letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):=asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t
    exact (actualPalmPointwiseRealLimitMeasurable _ (fun n=>(markedLineCylinderAdaptedIntegral_adapted S (G (r n)) t).measurable)).stronglyMeasurable
  refine ⟨B,?_,hB,?_⟩
  · let J:=fun n (z:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×NNReal)=>markedLineCylinderAdaptedIntegral S (G (r n)) z.2 z.1
    have hJ:∀n,Measurable (J n):=fun n=>markedLineCylinderAdaptedIntegral_jointMeasurable S (G (r n))
    change Measurable (actualPalmPointwiseRealLimit J)
    exact actualPalmPointwiseRealLimitMeasurable J hJ
  have hP:∀ᵐa∂μ,∀n,(markedLineCylinderAdaptedIntegral S (G n) 0 a=0)∧
    Continuous (fun t=>markedLineCylinderAdaptedIntegral S (G n) t a)∧Monotone (fun t=>markedLineCylinderAdaptedIntegral S (G n) t a):=
      ae_all_iff.mpr (fun n=>actualRankCorrectedCylinderBracket_path S hS ρ hρ hρ1 p hp (R n) L (hR n).1 hL hZ (F n) (hR n).2)
  filter_upwards [hU,hP] with a ha hp'
  let b:=fun t=>lineL1TimeIntegral true S Q t a
  let bN:=fun n t=>markedLineCylinderAdaptedIntegral S (G (r n)) t a
  have hL:∀t,Tendsto (fun n=>bN n t) atTop (𝓝 (b t)):=by
    intro t
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N,H⟩:=ha t (ε/2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.dist_eq]
    exact (H n hn t le_rfl).trans_lt (by linarith)
  have hEq:∀t,B t a=b t:=by
    intro t
    have H:=actualPalmPointwiseRealLimitTendsto (fun n=>markedLineCylinderAdaptedIntegral S (G (r n)) t) a (hL t).cauchySeq
    exact tendsto_nhds_unique H (hL t)
  refine ⟨hEq,?_,?_,?_⟩
  · rw [hEq 0];simp [b,lineL1TimeIntegral]
  · rw [show (fun t=>B t a)=b from funext hEq]
    have H:TendstoLocallyUniformly bN b atTop:=by
      rw [tendstoLocallyUniformly_iff_forall_isCompact]
      intro K hK
      obtain ⟨T,hT⟩:=hK.bddAbove
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N,H⟩:=ha T (ε/2) (by positivity)
      filter_upwards [eventually_ge_atTop N] with n hn
      intro t ht
      rw [Real.dist_eq,abs_sub_comm]
      exact (H n hn t (hT ht)).trans_lt (by linarith)
    exact H.continuous (Eventually.of_forall fun n=>(hp' (r n)).2.1)
  · intro s t hst
    change B s a≤B t a
    rw [hEq s,hEq t]
    exact le_of_tendsto_of_tendsto' (hL s) (hL t) (fun n=>(hp' (r n)).2.2 hst)
#print axioms rankCompletedBracket_path
end
end ASEP1D
