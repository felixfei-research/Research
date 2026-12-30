import ASEP1DRankCompletedBracketLLN
import ASEPGenericUnitMomentDominance
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem rankCorrectedCylinder_unitMoments (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1):
    ∃C:ℝ,0≤C∧∀s t:NNReal,s≤t→t-s≤1→∀r:ℕ,r≤4→
      let μ:=pathLaw S ρ hρ hρ1 p hp
      let M:=actualRankCorrectedCylinderMartingale S ρ p hp R F
      Integrable (fun a=>|M t a-M s a|^r) μ∧(∫a,|M t a-M s a|^r∂μ)≤C:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let M:=actualRankCorrectedCylinderMartingale S ρ p hp R F
  let E:=asepFiniteRangeMarkedEnvMartingale (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow R) (lineCylinderCoeff ρ R F.1)
  let G:=lineGeneratorLinear true S hS p hp L hL hZ F
  obtain ⟨B,hB⟩:=F.2.2.1
  obtain ⟨K,hK⟩:=G.2.2.1
  have hB0:0≤B:=(abs_nonneg _).trans (hB default)
  have hK0:0≤K:=(abs_nonneg _).trans (hK default)
  let A:=1+2*B+K
  let H:=4*(rankSquareCoefficientBound S p)^2+3*|rankFourthStepConstant S p|
  refine ⟨16*(1+A^4)*(H+1),by unfold A H;positivity,?_⟩
  intro s t hst hunit r hr
  let Z:=fun a=>|actualRankMartingale S p hp t a-actualRankMartingale S p hp s a|
  let X:=fun a=>M t a-M s a
  have hM:=actualRankCorrectedCylinderMartingale_natural S hS ρ hρ hρ1 p hp hpos R F
  have hX:AEStronglyMeasurable X μ:=((hM.2.1 t).sub (hM.2.1 s)).aestronglyMeasurable
  have hZI:Integrable (fun a=>(Z a)^4) μ:=by
    have he:∀a,(Z a)^4=(actualRankMartingale S p hp t a-actualRankMartingale S p hp s a)^4:=by intro a;unfold Z;rw [←abs_pow];exact abs_of_nonneg (by positivity)
    simp_rw [he]
    rcases eq_or_lt_of_le hst with he|he
    · subst t;simp
    · exact (actualRankMartingaleIncrement_fourthIntegrable S hS ρ hρ hρ1 p hp hpos s t he).1
  have hZ0:∀ᵐa∂μ,0≤Z a:=Eventually.of_forall fun a=>abs_nonneg _
  have hH:(∫a,(Z a)^4∂μ)≤H:=by
    have hts:s+(t-s)=t:=add_tsub_cancel_of_le hst
    have HH:=rankMartingale_intervalFourth S hS ρ hρ hρ1 p hp hpos s (t-s)
    rw [hts] at HH
    have hU:((t-s:NNReal):ℝ)≤1:=by exact_mod_cast hunit
    have hU0:0≤((t-s:NNReal):ℝ):=by positivity
    have he:∀a,(Z a)^4=(actualRankMartingale S p hp t a-actualRankMartingale S p hp s a)^4:=by intro a;unfold Z;rw [←abs_pow];exact abs_of_nonneg (by positivity)
    simp_rw [he]
    apply HH.trans
    unfold H
    have H1:((t-s:NNReal):ℝ)^2≤1:=by nlinarith
    have H2:=mul_le_mul_of_nonneg_left H1 (by positivity:(0:ℝ)≤4*(rankSquareCoefficientBound S p)^2)
    have H3:=mul_le_mul (le_abs_self (rankFourthStepConstant S p)) hU hU0 (abs_nonneg _)
    linarith
  have hBound:∀ᵐa∂μ,|X a|≤A*(Z a+1):=by
    filter_upwards [lineMarkedLiftedDynkin_allAE ρ hρ hρ1 S hS p hp hpos L R hL hR hZ F hF] with a ha
    have h1: E t a=F.1 (lineObserved true S a t)-F.1 (lineObserved true S a 0)-lineCylinderInterval true S G 0 t a:=by
      have H:=ha t
      unfold lineDynkinIncrement at H
      simpa only [zero_add,NNReal.coe_zero] using H.symm
    have h2:E s a=F.1 (lineObserved true S a s)-F.1 (lineObserved true S a 0)-lineCylinderInterval true S G 0 s a:=by
      have H:=ha s
      unfold lineDynkinIncrement at H
      simpa only [zero_add,NNReal.coe_zero] using H.symm
    have hI:=lineCylinderInterval_add true S G 0 s t a
    have hd:E t a-E s a=F.1 (lineObserved true S a t)-F.1 (lineObserved true S a s)-lineCylinderInterval true S G s t a:=by rw [h1,h2];linarith
    have hU:((t:ℝ)-(s:ℝ))≤1:=by rw [←NNReal.coe_sub hst];exact_mod_cast hunit
    have hU0:0≤(t:ℝ)-(s:ℝ):=sub_nonneg.mpr (by exact_mod_cast hst)
    have hb:=lineCylinderInterval_bound true S G K hK s t a
    rw [abs_of_nonneg hU0] at hb
    have hb':|E t a-E s a|≤2*B+K:=by
      rw [hd]
      have H1:=abs_sub (F.1 (lineObserved true S a t)-F.1 (lineObserved true S a s)) (lineCylinderInterval true S G s t a)
      have H2:=abs_sub (F.1 (lineObserved true S a t)) (F.1 (lineObserved true S a s))
      linarith [hB (lineObserved true S a t),hB (lineObserved true S a s),mul_le_mul_of_nonneg_left hU hK0]
    have he:X a=(actualRankMartingale S p hp t a-actualRankMartingale S p hp s a)+(E t a-E s a):=by unfold X M E actualRankCorrectedCylinderMartingale;ring
    rw [he]
    apply (abs_add_le _ _).trans
    change Z a+|E t a-E s a|≤A*(Z a+1)
    have hz:0≤Z a:=abs_nonneg _
    unfold A
    nlinarith [mul_nonneg hB0 hz,mul_nonneg hK0 hz]
  exact asepGenericUniformMomentDominance μ X Z hX hZI hZ0 A H (by unfold A;positivity) hBound hH r hr
#print axioms rankCorrectedCylinder_unitMoments
end
end ASEP1D
