import ASEP1DActualRankMartingaleCadlag
import ASEPGenericL4CountableMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3500000
theorem actualRankMartingale_intervalFourthMaximal (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (r T:NNReal) (ε:ℝ) (hε:0<ε):
    (pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |actualRankMartingale S p hp (r+t) a-actualRankMartingale S p hp r a|}
      ≤ENNReal.ofReal ((4*(rankSquareCoefficientBound S p)^2*(T:ℝ)^2+3*rankFourthStepConstant S p*(T:ℝ))/ε^4):=by
  let D:=embeddedSupport S
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let M:=actualRankMartingale S p hp
  let F:=fun t a=>M (r+t) a-M r a
  let ms:=fun t=>asepFiniteRangeMarkedNaturalPast D (r+t)
  let A:=actualPalmDenseMaximalTimes T
  obtain ⟨times,he⟩:=(actualPalmDenseMaximalTimesCountable T).exists_eq_range (show A.Nonempty from ⟨⟨T,le_rfl⟩,Or.inr rfl⟩)
  have hM:=actualRankMartingale_natural S hS ρ hρ hρ1 p hp hpos
  have hf:∀t:NNReal,@StronglyMeasurable _ ℝ _ (ms t) (F t):=fun t=>(hM.1 _).sub ((hM.1 r).mono (asepFiniteRangeMarkedNaturalPastMono D (le_add_of_nonneg_right (zero_le t))))
  have hLp(t:NNReal):MemLp (F t) 4 μ:=(actualRankMartingale_memLp4 S hS ρ hρ hρ1 p hp hpos (r+t)).sub (actualRankMartingale_memLp4 S hS ρ hρ hρ1 p hp hpos r)
  have hMar:∀t:{s:NNReal//s≤T},∀B,@MeasurableSet _ (ms t.1) B→∫a in B,F T a-F t.1 a ∂μ=0:=by
    intro t B hB
    have hI:∀v,Integrable (F v) μ:=fun v=>(hM.2.1 _).sub (hM.2.1 _)
    rw [integral_sub (hI T).integrableOn (hI t.1).integrableOn]
    unfold F
    rw [integral_sub (hM.2.1 _).integrableOn (hM.2.1 r).integrableOn,
      integral_sub (hM.2.1 _).integrableOn (hM.2.1 r).integrableOn,
      hM.2.2 (r+t.1) (r+T) (add_le_add_left t.2 _) B hB,sub_self]
  have H:=asepGenericL4CountableTimeMaximal μ (fun t:{s:NNReal//s≤T}=>ms t.1)
    (fun t u htu=>asepFiniteRangeMarkedNaturalPastMono D (add_le_add_left (show t.1≤u.1 from htu) r)) (fun t=>asepFiniteRangeMarkedNaturalPastLE D _)
    (fun t=>F t.1) (F T) ((hf T).mono (asepFiniteRangeMarkedNaturalPastLE D _))
    (fun t=>hLp t.1) (hLp T) (fun t=>hf t.1) hMar ε hε times
  have hH:μ {a|∃t:NNReal,t≤T∧ε < |F t a| }≤μ {a|∃n:ℕ,ε < |F (times n).1 a| }:=by
    apply measure_mono_ae
    filter_upwards [actualRankMartingale_cadlagAE S hS ρ hρ hρ1 p hp] with a hm ha
    obtain ⟨s,hs,h⟩:=(actualPalmDenseMaximalTimesHit F a T ε (actualPalmRightContinuousShift M a hm.1 r)).mp ha
    rw [he] at hs
    obtain ⟨n,rfl⟩:=hs
    exact ⟨n,h⟩
  apply (hH.trans H).trans
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact rankMartingale_intervalFourth S hS ρ hρ hρ1 p hp hpos r T
#print axioms actualRankMartingale_intervalFourthMaximal
end
end ASEP1D
