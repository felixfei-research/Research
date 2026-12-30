import ASEP1DLeftVacancyFrontStopReady
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem leftVacancyFrontStop_readyDefectIntegral (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (Q K R:ℕ)
    (hQ:2*L<(Q:ℤ)) (hK:0<K) (T:NNReal) (hT:0<T)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:∀ᵐω∂(pathLaw S ρ hρ hρ1 p hp).restrict B,actualAmbientOrderEnvAdapted S 0 ω∈leftVacancyFrontGoodSet Q K R)
    (ε:ℝ) (hε:0<ε):
    ∀ᶠn:ℕ in atTop,
      (pathLaw S ρ hρ hρ1 p hp).real B-
        (∫ω in B,anchorReadyIndicator Q (actualAmbientOrderEnvAdapted S (ambientMeshStopTime S (leftVacancyFrontGoodSet Q K R) T n ω) ω) ∂pathLaw S ρ hρ hρ1 p hp)-
        (∫ω in B,leftVacancyFrontClipped R (actualAmbientOrderEnvAdapted S (ambientMeshStopTime S (leftVacancyFrontGoodSet Q K R) T n ω) ω) ∂pathLaw S ρ hρ hρ1 p hp)/(K:ℝ)-
        (∫ω in B,(ambientMeshStopTime S (leftVacancyFrontGoodSet Q K R) T n ω:ℝ) ∂pathLaw S ρ hρ hρ1 p hp)/(T:ℝ)≤ε:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let G:=leftVacancyFrontGoodSet Q K R
  have hG:=leftVacancyFrontGoodSet_measurable Q K R
  let τ:=ambientMeshStopTime S G T
  let η:=fun n ω=>actualAmbientOrderEnvAdapted S (τ n ω) ω
  let F:=fun n ω=>anchorReadyIndicator Q (η n ω)
  let H:=fun n ω=>leftVacancyFrontClipped R (η n ω)
  let X:=fun n ω=>1-F n ω-H n ω/(K:ℝ)-(τ n ω:ℝ)/(T:ℝ)
  have hM(n:ℕ):Measurable (X n):=by
    unfold X
    exact ((measurable_const.sub ((anchorReadyIndicator_measurable Q).comp (ambientMeshStop_evalMeasurable S G hG T n))).sub (((leftVacancyFrontClipped_measurable R).comp (ambientMeshStop_evalMeasurable S G hG T n)).div measurable_const)).sub (((show Measurable (fun x:NNReal=>(x:ℝ)) by fun_prop).comp (ambientMeshStopTime_measurable S G hG T n)).div measurable_const)
  have hK0:0<(K:ℝ):=by exact_mod_cast hK
  have hT0:0<(T:ℝ):=by exact_mod_cast hT
  let C:ℝ:=3+R/(K:ℝ)
  have hC:0≤C:=by unfold C;positivity
  have hBD(n:ℕ):∀ᵐω∂μ.restrict B,|X n ω|≤C:=Eventually.of_forall fun ω=>by
    unfold X C
    have h1:=anchorReadyIndicator_bound Q (η n ω)
    have h2:=leftVacancyFrontClipped_bound R (η n ω)
    have h3:|(τ n ω:ℝ)/(T:ℝ)|≤1:=by
      rw [abs_of_nonneg (by positivity),div_le_iff₀ hT0,one_mul]
      exact NNReal.coe_le_coe.mpr (ambientMeshStopTime_le S G T n ω)
    calc
      _≤|1-F n ω-H n ω/(K:ℝ)|+|(τ n ω:ℝ)/(T:ℝ)|:=abs_sub _ _
      _≤(|1-F n ω|+|H n ω/(K:ℝ)|)+1:=add_le_add (abs_sub _ _) h3
      _≤_:=by
        rw [abs_div,abs_of_pos hK0]
        have h4:|1-F n ω|≤2:=(abs_sub _ _).trans (by change |(1:ℝ)|+|F n ω|≤2;rw [abs_one];change |F n ω|≤1 at h1;linarith)
        have h5:|H n ω|/(K:ℝ)≤R/(K:ℝ):=div_le_div_of_nonneg_right h2 hK0.le
        linarith
  have hE:=leftVacancyFrontStop_readyDefectAE S hS ρ hρ hρ1 p hp L hL hZ Q K R hQ hK T hT B hB
  have ht:=boundedPositiveError_integralZero (μ.restrict B) X (fun n=>(hM n).stronglyMeasurable.aestronglyMeasurable) C hC hBD (fun _=>0) tendsto_const_nhds hE
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  have hF:=ambientMeshStop_evalIntegrable S ρ hρ hρ1 p hp G hG T n (anchorReadyIndicator Q) (anchorReadyIndicator_measurable Q) 1 (anchorReadyIndicator_bound Q)
  have hH:=ambientMeshStop_evalIntegrable S ρ hρ hρ1 p hp G hG T n (leftVacancyFrontClipped R) (leftVacancyFrontClipped_measurable R) R (leftVacancyFrontClipped_bound R)
  have hτ:=ambientMeshStop_timeIntegrable S ρ hρ hρ1 p hp G hG T n
  have hI:Integrable (X n) μ:=((integrable_const _).sub hF).sub (hH.div_const _)|>.sub (hτ.div_const _)
  have hP:Integrable (fun ω=>max 0 (X n ω)) μ:=by
    apply Integrable.mono' hI.norm ((continuous_const.max continuous_id).comp_aestronglyMeasurable hI.aestronglyMeasurable)
    exact Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _),max_le_iff,Real.norm_eq_abs];exact ⟨abs_nonneg _,le_abs_self _⟩
  have Hupper:(∫ω in B,X n ω ∂μ)≤ε:=(integral_mono (μ:=μ.restrict B) hI.integrableOn hP.integrableOn (fun ω=>le_max_right _ _)).trans hn.le
  change (∫ω in B,1-F n ω-H n ω/(K:ℝ)-(τ n ω:ℝ)/(T:ℝ) ∂μ)≤ε at Hupper
  have hF':Integrable (F n) μ:=hF
  have hH':Integrable (H n) μ:=hH
  have hτ':Integrable (fun ω=>(τ n ω:ℝ)) μ:=hτ
  rw [integral_sub (f:=fun ω=>1-F n ω-H n ω/(K:ℝ)) (g:=fun ω=>(τ n ω:ℝ)/(T:ℝ)) (((integrable_const (1:ℝ)).sub hF').sub (hH'.div_const _)).integrableOn (hτ'.div_const _).integrableOn,
    integral_sub (f:=fun ω=>1-F n ω) (g:=fun ω=>H n ω/(K:ℝ)) ((integrable_const (1:ℝ)).sub hF').integrableOn (hH'.div_const _).integrableOn,
    integral_sub (f:=fun _=>1) (g:=F n) (integrable_const (1:ℝ)) hF'.integrableOn,integral_div,integral_div,
    integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at Hupper
  exact Hupper
#print axioms leftVacancyFrontStop_readyDefectIntegral
end
end ASEP1D
