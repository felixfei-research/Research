import ASEP1DRankVariationIncrementBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2600000
theorem exp_sub_one_small (x A:ℝ) (hx:0≤x) (hA:x≤A):Real.exp x-1≤x*Real.exp A:=by
  have H:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_nonneg x)
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at H
  have H2:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hA) hx
  nlinarith
theorem actualRankJumpWeight_nonneg (S:Finset ℤ) (s t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    0≤(actualRankJumpWeight S a s t abs:ℝ):=by
  unfold actualRankJumpWeight
  split_ifs
  · exact_mod_cast Finset.sum_nonneg (fun i hi=>by split_ifs <;> simp)
  · norm_num
theorem actualRankVariation_fourthMoment (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s<t):
    Integrable (fun a=>(actualRankJumpWeight S a s t abs:ℝ)^4) (pathLaw S ρ hρ hρ1 p hp)∧
    (∫a,(actualRankJumpWeight S a s t abs:ℝ)^4∂pathLaw S ρ hρ hρ1 p hp)≤
      Real.exp (fourthLinearConstant (rankStepBound S)*rankMeshUniformMoment S p s t)-1:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let V:=fun a=>(actualRankJumpWeight S a s t abs:ℝ)
  obtain ⟨hI,hB⟩:=actualRankVariation_fourthExpBound S hS ρ hρ hρ1 p hp hpos s t hst
  have hV:∀a,0≤V a:=actualRankJumpWeight_nonneg S s t
  have hL:∀a,V a^4≤(1+V a)^4-1:=by intro a; nlinarith [hV a,sq_nonneg (V a),mul_nonneg (hV a) (sq_nonneg (V a))]
  have hVM: AEStronglyMeasurable V μ:=(actualRankVariation_L2 S hS ρ hρ hρ1 p hp hpos s t hst).aestronglyMeasurable
  have hI':Integrable (fun a=>V a^4) μ:=(hI.sub (integrable_const 1)).mono' (hVM.pow 4) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)];exact hL a)
  refine ⟨hI',?_⟩
  have H:=integral_mono hI' (hI.sub (integrable_const 1)) hL
  simp only [Pi.sub_apply] at H
  rw [integral_sub hI (integrable_const _),integral_const] at H
  simp only [measureReal_univ_eq_one,one_smul] at H
  exact H.trans (sub_le_sub_right hB 1)
theorem actualRankMartingaleIncrement_fourthIntegrable (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s<t):
    Integrable (fun a=>(actualRankMartingale S p hp t a-actualRankMartingale S p hp s a)^4) (pathLaw S ρ hρ hρ1 p hp)∧
    (∫a,(actualRankMartingale S p hp t a-actualRankMartingale S p hp s a)^4∂pathLaw S ρ hρ hρ1 p hp)≤
      8*(Real.exp (fourthLinearConstant (rankStepBound S)*rankMeshUniformMoment S p s t)-1+(rankDriftBound S p*((t:ℝ)-(s:ℝ)))^4):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let V:=fun a=>(actualRankJumpWeight S a s t abs:ℝ)
  let C:=rankDriftBound S p*((t:ℝ)-(s:ℝ))
  let M:=fun a=>actualRankMartingale S p hp t a-actualRankMartingale S p hp s a
  have hC:0≤C:=mul_nonneg ((abs_nonneg _).trans (rankDrift_bound S p hp default)) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst.le))
  obtain ⟨hI,hB⟩:=actualRankVariation_fourthMoment S hS ρ hρ hρ1 p hp hpos s t hst
  have hPt:∀ᵐa∂μ, M a^4≤8*(V a^4+C^4):=by
    filter_upwards [actualRankMartingaleIncrement_variationBound S hS ρ hρ hρ1 p hp hpos s t hst.le] with a ha
    have h:=pow_le_pow_left₀ (abs_nonneg (M a)) ha 4
    rw [show |M a|^4=(M a)^4 by simp only [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_abs]] at h
    have H1:(V a+C)^2≤2*((V a)^2+C^2):=by nlinarith [sq_nonneg (V a-C)]
    have H2:(V a+C)^4≤4*((V a)^2+C^2)^2:=by
      have H:=pow_le_pow_left₀ (sq_nonneg (V a+C)) H1 2
      nlinarith only [H]
    have H3:4*((V a)^2+C^2)^2≤8*((V a)^4+C^4):=by nlinarith [sq_nonneg ((V a)^2-C^2)]
    exact h.trans (H2.trans H3)
  have hMi:AEStronglyMeasurable M μ:=((actualRankMartingale_squareIntegrable S hS ρ hρ hρ1 p hp hpos t).aestronglyMeasurable.sub (actualRankMartingale_squareIntegrable S hS ρ hρ hρ1 p hp hpos s).aestronglyMeasurable)
  have hVI:Integrable (fun a=>8*(V a^4+C^4)) μ:=(hI.add (integrable_const _)).const_mul _
  have hM:Integrable (fun a=>M a^4) μ:=hVI.mono' (hMi.pow 4) (by filter_upwards [hPt] with a ha;rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)];exact ha)
  refine ⟨hM,?_⟩
  have H:=integral_mono_ae hM hVI hPt
  rw [integral_const_mul,integral_add hI (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul] at H
  exact H.trans (mul_le_mul_of_nonneg_left (add_le_add_right hB _) (by norm_num))
#print axioms exp_sub_one_small
#print axioms actualRankJumpWeight_nonneg
#print axioms actualRankVariation_fourthMoment
#print axioms actualRankMartingaleIncrement_fourthIntegrable
end
end ASEP1D
