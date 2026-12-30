import ASEP1DMarkedLiftedDynkin
import ASEPFiniteRangeMarkedCompletedEnvJointMeasurable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem lineMarkedCompletedEnvPath (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (j:LineJumpL2 ρ hρ hρ1 S) (F:ℕ→LineCylinderSpace)
    (hJ:Tendsto (fun n=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j)):
    ∃R:ℕ→ℤ,(∀n,0≤R n∧orderPhysicalSupport (R n) (F n).1)∧
    ∃r:ℕ→ℕ,StrictMono r∧
    let D:=embeddedSupport S
    let q:=embeddedRate p
    let V:=fun n=>lineCylinderWindow (R n)
    let g:=fun n=>lineCylinderCoeff ρ (R n) (F n).1
    let M:=asepFiniteRangeMarkedCompletedEnvMartingale D ρ q V g r
    let μ:=pathLaw S ρ hρ hρ1 p hp
    Measurable (fun z:ASEPFiniteRangeMarkedRealTimePath D×NNReal=>M z.2 z.1)∧
    (∀t,@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast D t) (M t))∧
    (∀t,∃hG:MemLp (M t) 2 μ,Tendsto (fun n=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ (F n) t) atTop (𝓝 (hG.toLp (M t)))∧
      ‖hG.toLp (M t)‖^2=(t:ℝ)*‖j‖^2)∧
    (∀s t:NNReal,s≤t→∀B:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) B→
      (∫a in B,M t a∂μ)=∫a in B,M s a∂μ)∧
    ∀ᵐa∂μ,(∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,|asepFiniteRangeMarkedEnvMartingale D ρ q (V (r n)) (g (r n)) t a-M t a|≤ε)∧
      (∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[≥] t) (𝓝 (M t.toNNReal a)))∧
      (∀t:ℝ,0<t→∃L:ℝ,Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[<] t) (𝓝 L)):=by
  choose R hR hSupport using fun n=>(F n).2.2.2
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let V:=fun n=>lineCylinderWindow (R n)
  let g:=fun n=>lineCylinderCoeff ρ (R n) (F n).1
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hD:=embeddedSupport_nonzero S hS
  have hq:=embeddedRate_nonneg p hp
  have hqp:0<∑z∈D,q z:=by unfold D q;rw [embeddedSupport_total];exact hpos
  have hg:∀n B,¬B⊆V n→g n B=0:=fun n=>lineCylinderCoeff_support ρ (R n) (F n).1
  have hReal:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0:=by
    intro n η
    rw [lineCylinderCoeff_eval ρ hρ hρ1 (R n) (F n).1 (hSupport n)];rfl
  have hC:∀ε:ℝ,0<ε→∃N:ℕ,∀m≥N,∀n≥N,actualPalmGraphEnergy
      ((actualPalmCylinderLp (V m) (g m) (hg m),asepFiniteRangeCylinderGeneratorLp ρ D q (V m) (g m) (hg m))-
       (actualPalmCylinderLp (V n) (g n) (hg n),asepFiniteRangeCylinderGeneratorLp ρ D q (V n) (g n) (hg n)))<ε:=by
    intro ε hε
    obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hJ.cauchySeq (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨N,fun m hm n hn=>?_⟩
    have H:=hN m hm n hn
    rw [dist_eq_norm] at H
    have he:=lineLiftedCylinderGraph_energyDistance ρ hρ hρ1 S hS p hp hpos L (R m) (R n) hL (hR m) (hR n) hZ (F m) (F n) (hSupport m) (hSupport n)
    have Hs:‖lineJumpVector true ρ hρ hρ1 S hS p L hZ (F m)-lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)‖^2<ε:=by
      rw [←Real.sq_sqrt hε.le];exact (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr H
    change 2*actualPalmGraphEnergy _= _ at he
    linarith
  obtain ⟨r,hr,hA⟩:=asepFiniteRangeMarkedEnergyCauchyUniformPathLimit D hD ρ hρ hρ1 q hq hqp V g hg hReal hC
  let M:=asepFiniteRangeMarkedCompletedEnvMartingale D ρ q V g r
  have hEq(n:ℕ)(t:NNReal):lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ (F n) t=
      asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 q hq hqp (V n) (g n) t:=
      lineMarkedLiftedDynkin_L2 ρ hρ hρ1 S hS p hp hpos L (R n) hL (hR n) hZ (F n) (hSupport n) t
  have hL2(t:NNReal):∃hG:MemLp (M t) 2 μ,Tendsto (fun n=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ (F n) t) atTop (𝓝 (hG.toLp (M t)))∧
      ‖hG.toLp (M t)‖^2=(t:ℝ)*‖j‖^2:=by
    obtain ⟨K,I,hKB,hIB,hK,hI,hE⟩:=lineGraphEndpoint_boundedFactorizationExactBoth true S hS ρ hρ hρ1 p hp hpos L hL hZ t
    have hT:Tendsto (fun n=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ (F n) t) atTop (𝓝 (K j)):=by
      have H:=K.continuous.continuousAt.tendsto.comp hJ
      change Tendsto (fun n=>K (lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n))) atTop (𝓝 (K j)) at H
      simpa only [hK] using H
    have hTs:=hT.comp hr.tendsto_atTop
    change Tendsto (fun n=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ (F (r n)) t) atTop (𝓝 (K j)) at hTs
    simp_rw [hEq] at hTs
    have hAE:∀ᵐa∂μ,CauchySeq (fun n=>asepFiniteRangeMarkedEnvMartingale D ρ q (V (r n)) (g (r n)) t a):=by
      filter_upwards [hA] with a ha
      exact ha.1 t
    obtain ⟨hG,hGE⟩:=asepFiniteRangeMarkedCompletedEnvMartingaleL2 D ρ hρ hρ1 q hq hqp V g r t (K j) hTs hAE
    let A:=lineJumpLinear true ρ hρ hρ1 S hS p L hZ
    let Q:=(LinearMap.range A).topologicalClosure
    have hQ:IsClosed (Q:Set (LineJumpL2 ρ hρ hρ1 S)):=(LinearMap.range A).isClosed_topologicalClosure
    have hj:j∈Q:=hQ.mem_of_tendsto hJ (Eventually.of_forall (fun n=>(LinearMap.range A).le_topologicalClosure (LinearMap.mem_range.mpr ⟨F n,rfl⟩)))
    have hN:=lineJumpRange_isometry true S hS ρ hρ hρ1 p hp hpos L hL hZ t K hK j hj
    change MemLp (M t) 2 μ at hG
    change hG.toLp (M t)=K j at hGE
    refine ⟨hG,?_⟩
    rw [hGE,hN,mul_pow,Real.sq_sqrt (NNReal.coe_nonneg t)]
    exact ⟨hT,rfl⟩
  refine ⟨R,fun n=>⟨hR n,hSupport n⟩,r,hr,asepFiniteRangeMarkedCompletedEnvMartingaleJointMeasurable D ρ q V g r,fun t=>asepFiniteRangeMarkedCompletedEnvMartingaleAdapted D ρ q V g r t,hL2,?_,?_⟩
  · intro s t hst B hB
    obtain ⟨hGs,hLs,_⟩:=hL2 s
    obtain ⟨hGt,hLt,_⟩:=hL2 t
    simp_rw [hEq] at hLs hLt
    have hB':MeasurableSet B:=(asepFiniteRangeMarkedNaturalPastLE D) s B hB
    have Hs:=actualPalmL2SetIntegralLimit μ B hB' (fun n=>asepFiniteRangeMarkedEnvMartingale D ρ q (V n) (g n) s)
      (fun n=>asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 q hq hqp (V n) (g n) s) (M s) hGs hLs
    have Ht:=actualPalmL2SetIntegralLimit μ B hB' (fun n=>asepFiniteRangeMarkedEnvMartingale D ρ q (V n) (g n) t)
      (fun n=>asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 q hq hqp (V n) (g n) t) (M t) hGt hLt
    apply tendsto_nhds_unique Ht
    apply Hs.congr'
    exact Eventually.of_forall (fun n=>((asepFiniteRangeMarkedEnvCylinderMartingale D ρ hρ hρ1 q hq hqp (V n) (g n) (hg n)).2.2 s t hst B hB).symm)
  · filter_upwards [hA,asepFiniteRangeMarkedCompletedEnvCadlagAE D ρ hρ hρ1 q hq hqp V g r (hA.mono (fun a ha=>ha.2))] with a ha hc
    exact ⟨ha.2,hc⟩
#print axioms lineMarkedCompletedEnvPath
end
end ASEP1D
