import ASEP1DLabFieldMartingaleRight
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
def labFieldSquareRateBound (S D:Finset ℤ) (p:ℤ→ℝ) (q:ℤ→ℤ→ℝ):ℝ:=
  ∑i:{z:Site//z∈embeddedSupport S},∑u∈D,p i.val.1*(q u i.val.1)^2
theorem labFieldSquareRateBound_nonneg (S D:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (q:ℤ→ℤ→ℝ):
    0≤labFieldSquareRateBound S D p q:=Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun u _=>mul_nonneg (hp i.val.1) (sq_nonneg _)
theorem labFieldSquareRate_absBound (S D:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (q:ℤ→ℤ→ℝ) (η:ℤ→Bool):
    |labFieldRate S D p (fun u z=>(q u z)^2) η|≤labFieldSquareRateBound S D p q:=by
  unfold labFieldRate labFieldSquareRateBound
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro u hu
  rw [abs_mul,abs_of_nonneg (mul_nonneg (hp _) (sq_nonneg _))]
  exact mul_le_of_le_one_right (mul_nonneg (hp _) (sq_nonneg _)) (labArrowGateReal_bound η u i.val.1)
theorem labFieldMartingale_terminalBound (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0) (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C) (s t:NNReal) (hst:s≤t):
    (∫a,(labFieldMartingale S D p q t a-labFieldMartingale S D p q s a)^2∂pathLaw S ρ hρ hρ1 p hp)≤
      labFieldSquareRateBound S D p q*((t:ℝ)-(s:ℝ)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have H:=labFieldMartingale_incrementEnergy S D hS ρ hρ hρ1 p hp hpos q hq C hC hBq s t hst Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at H
  rw [H]
  apply (le_abs_self _).trans
  rw [←Real.norm_eq_abs]
  have H':=norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun a=>∫v in (s:ℝ)..(t:ℝ),labFieldRate S D p (fun u z=>(q u z)^2) (actualLabOccupation S a v.toNNReal)) (C:=labFieldSquareRateBound S D p q*((t:ℝ)-(s:ℝ))) (Eventually.of_forall fun a=>by
    have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(s:ℝ)) (b:=(t:ℝ)) (C:=labFieldSquareRateBound S D p q) (f:=fun v=>labFieldRate S D p (fun u z=>(q u z)^2) (actualLabOccupation S a v.toNNReal)) (fun v _=>by rw [Real.norm_eq_abs];exact labFieldSquareRate_absBound S D p hp q _)
    rwa [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))] at h)
  simpa only [measureReal_univ_eq_one,mul_one] using H'
theorem labFieldMartingale_intervalMaximal (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0) (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C) (r T:NNReal) (ε:ℝ) (hε:0<ε):
    (pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |labFieldMartingale S D p q (r+t) a-labFieldMartingale S D p q r a|}≤
      ENNReal.ofReal (labFieldSquareRateBound S D p q*(T:ℝ)/ε^2):=by
  let E:=embeddedSupport S
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let M:=labFieldMartingale S D p q
  let F:=fun t a=>M (r+t) a-M r a
  let ms:=fun t=>asepFiniteRangeMarkedNaturalPast E (r+t)
  let A:=actualPalmDenseMaximalTimes T
  obtain ⟨times,he⟩:=(actualPalmDenseMaximalTimesCountable T).exists_eq_range (show A.Nonempty from ⟨⟨T,le_rfl⟩,Or.inr rfl⟩)
  have hM:=labFieldMartingale_natural S D hS ρ hρ hρ1 p hp hpos q hq C hC hBq
  have hf:∀t:NNReal,@StronglyMeasurable _ ℝ _ (ms t) (F t):=fun t=>(hM.1 _).sub ((hM.1 r).mono (asepFiniteRangeMarkedNaturalPastMono E (le_add_of_nonneg_right (zero_le t))))
  have hL:=labFieldMartingale_memLp2 S D hS ρ hρ hρ1 p hp hpos q hq C hC hBq
  have hLp(t:NNReal):MemLp (F t) 2 μ:=(hL _).sub (hL _)
  have hMar:∀t:{s:NNReal//s≤T},∀B,@MeasurableSet _ (ms t.1) B→∫a in B,F T a-F t.1 a∂μ=0:=by
    intro t B hB
    have hI:∀v,Integrable (F v) μ:=fun v=>(hM.2.1 _).sub (hM.2.1 _)
    rw [integral_sub (hI T).integrableOn (hI t.1).integrableOn]
    unfold F
    rw [integral_sub (hM.2.1 _).integrableOn (hM.2.1 r).integrableOn,
      integral_sub (hM.2.1 _).integrableOn (hM.2.1 r).integrableOn,
      hM.2.2 (r+t.1) (r+T) (add_le_add_left t.2 _) B hB,sub_self]
  have H:=actualPalmL2CountableTimeMaximal μ (fun t:{s:NNReal//s≤T}=>ms t.1)
    (fun t u htu=>asepFiniteRangeMarkedNaturalPastMono E (add_le_add_left (show t.1≤u.1 from htu) r)) (fun t=>asepFiniteRangeMarkedNaturalPastLE E _)
    (fun t=>F t.1) (F T) (fun t=>hLp t.1) (hLp T) (fun t=>hf t.1) hMar ε hε times
  have hH:μ {a|∃t:NNReal,t≤T∧ε < |F t a| }≤μ {a|∃n:ℕ,ε < |F (times n).1 a| }:=by
    apply measure_mono_ae
    filter_upwards [labFieldMartingale_rightAE S D hS ρ hρ hρ1 p hp q hq C hC hBq] with a hm ha
    obtain ⟨s,hs,h⟩:=(actualPalmDenseMaximalTimesHit F a T ε (actualPalmRightContinuousShift M a hm r)).mp ha
    rw [he] at hs
    obtain ⟨n,rfl⟩:=hs
    exact ⟨n,h⟩
  apply (hH.trans H).trans
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have HB:=labFieldMartingale_terminalBound S D hS ρ hρ hρ1 p hp hpos q hq C hC hBq r (r+T) (le_add_of_nonneg_right (zero_le _))
  simpa only [NNReal.coe_add,add_sub_cancel_left] using HB
#print axioms labFieldSquareRateBound_nonneg
#print axioms labFieldSquareRate_absBound
#print axioms labFieldMartingale_terminalBound
#print axioms labFieldMartingale_intervalMaximal
end
end ASEP1D
