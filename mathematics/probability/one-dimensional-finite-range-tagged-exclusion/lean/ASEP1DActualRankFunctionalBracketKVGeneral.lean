import ASEP1DActualRankFunctionalBracketKV
import ASEP1DActualRankFunctionalKVGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRankFunctionalBracketKV_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hm:(∑z∈S,p z*(z:ℝ))≠0):
    ∃j:LineJumpL2 ρ hρ hρ1 S,∃F:ℕ→LineCylinderSpace,∃R:ℕ→ℤ,
    ∃hR:∀n,0≤R n∧orderPhysicalSupport (R n) (F n).1,
    Tendsto (fun n=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j)∧
    ∃N:NNReal→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ,∃Q:Lp ℝ 1 (palmMeasure ρ hρ hρ1),
    ∃B:NNReal→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ,
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let σ:=‖rankRawArrowVector ρ hρ hρ1 S p L hZ+j‖^2
    asepFiniteRangeMarkedNaturalMartingaleProperty (embeddedSupport S) μ N∧
    (∀t,MemLp (N t) 2 μ)∧
    asepFiniteRangeMarkedNaturalMartingaleProperty (embeddedSupport S) μ (fun t a=>(N t a)^2-B t a)∧
    (∀t,Integrable (B t) μ)∧
    Tendsto (fun n=>rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp (R n) L (hR n).1 (by omega) hZ (F n) (hR n).2) atTop (𝓝 Q)∧
    (∫η,Q η∂palmMeasure ρ hρ hρ1)=σ∧
    (∀ᵐη∂palmMeasure ρ hρ hρ1,0≤Q η)∧
    (∀ᵐa∂μ,(∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>N v.toNNReal a) (𝓝[≥] t) (𝓝 (N t.toNNReal a)))∧
      (∀t:ℝ,0<t→∃u:ℝ,Tendsto (fun v:ℝ=>N v.toNNReal a) (𝓝[<] t) (𝓝 u)))∧
    (∀ᵐa∂μ,(∀t,B t a=lineL1TimeIntegral true S Q t a)∧B 0 a=0∧Continuous (fun t=>B t a)∧Monotone (fun t=>B t a))∧
    (∀t,(∫a,(N t a)^2∂μ)=(t:ℝ)*σ)∧
    ∀ε:ℝ,0<ε→Tendsto (fun T:NNReal=>μ {a|∃t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ)< |(actualOrderRank S a t:ℝ)-N t a|}) atTop (𝓝 0):=by
  obtain ⟨j,F,hJ,M,hJoint,hN,hNL,hM,hCad,hFunc⟩:=actualRankFunctionalKV_general ρ hρ hρ1 S p hp δ hδ hControl hS hsym L hL hZ hpos hm
  choose R hR hF using fun n=>(F n).2.2.2
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let N:=fun t a=>actualRankMartingale S p hp t a+M t a
  let σ:=‖rankRawArrowVector ρ hρ hρ1 S p L hZ+j‖^2
  obtain ⟨Q,B,hQ,hMean,hQ0,hSq,hBP,hBI⟩:=rankCompletedSquareMartingale S hS ρ hρ hρ1 p hp hpos L (by omega) hZ F R (fun n=>⟨hR n,hF n⟩) j hJ M
    (fun t=>⟨(hM t).choose,(hM t).choose_spec.1⟩) hN
  refine ⟨j,F,R,fun n=>⟨hR n,hF n⟩,hJ,N,Q,B,hN,hNL,hSq,hBI,?_,hMean,hQ0,hCad,hBP,?_,hFunc⟩
  · exact hQ
  · intro t
    have hM0:∀ᵐa∂μ,M 0 a=0:=by
      have H:‖(hM 0).choose.toLp (M 0)‖^2=0:=by simpa using (hM 0).choose_spec.2
      have H0:(hM 0).choose.toLp (M 0)=0:=norm_eq_zero.mp (by nlinarith : ‖(hM 0).choose.toLp (M 0)‖=0)
      filter_upwards [MemLp.coeFn_toLp (hM 0).choose,Lp.coeFn_zero ℝ 2 μ] with a ha h0
      rw [H0] at ha
      rw [h0] at ha
      exact ha.symm
    have h0:∀ᵐa∂μ,N 0 a=0:=by
      filter_upwards [hM0,actualRankMartingale_exactAllAE S hS ρ hρ hρ1 p hp] with a ha hb
      unfold N
      rw [ha,hb 0,sub_self,actualRankDriftIntegral,intervalIntegral.integral_same]
      norm_num
    have H0:(∫a,(N 0 a)^2-B 0 a∂μ)=0:=by
      apply integral_eq_zero_of_ae
      filter_upwards [h0,hBP] with a ha hb
      rw [ha,hb.2.1];norm_num
    have H:=hSq.2.2 0 t (zero_le _) univ MeasurableSet.univ
    simp only [Measure.restrict_univ] at H
    rw [H0,integral_sub ((memLp_two_iff_integrable_sq (hNL t).aestronglyMeasurable).mp (hNL t)) (hBI t)] at H
    have Hmean:∫a,B t a∂μ=(t:ℝ)*σ:=by
      have H':=(lineStationaryL1_integral_mean true S hS ρ hρ hρ1 p hp hpos Q (Lp.stronglyMeasurable Q).measurable (memLp_one_iff_integrable.mp (Lp.memLp Q)) 0 t (zero_le _)).2
      have he:(B t)=ᵐ[μ] lineL1TimeIntegral true S Q t:=hBP.mono fun a ha=>ha.1 t
      rw [integral_congr_ae he]
      rw [NNReal.coe_zero,sub_zero,hMean] at H'
      exact H'
    linarith
#print axioms actualRankFunctionalBracketKV_general
end
end ASEP1D
