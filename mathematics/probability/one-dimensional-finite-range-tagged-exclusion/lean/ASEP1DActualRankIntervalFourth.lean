import ASEP1DRankSquareGeneralWeight
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem actualRankMartingale_intervalSecond (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (r s:NNReal) (hrs:r≤s):
    (∫a,(actualRankMartingale S p hp s a-actualRankMartingale S p hp r a)^2∂pathLaw S ρ hρ hρ1 p hp)≤rankSquareCoefficientBound S p*((s:ℝ)-(r:ℝ)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have H:=rankMartingale_weightedSquareGeneral S hS ρ hρ hρ1 p hp hpos r s hrs (fun _=>1) stronglyMeasurable_const (memLp_const (1:ℝ))
  simpa [integral_const,measureReal_univ_eq_one] using H
theorem rankMartingale_intervalFourthStep (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (r s d:NNReal) (hrs:r≤s) (hd:0<d) (hd1:d≤1):
    (∫a,(actualRankMartingale S p hp (s+d) a-actualRankMartingale S p hp r a)^4∂pathLaw S ρ hρ hρ1 p hp)≤
      (∫a,(actualRankMartingale S p hp s a-actualRankMartingale S p hp r a)^4∂pathLaw S ρ hρ hρ1 p hp)+
      8*(rankSquareCoefficientBound S p)^2*(d:ℝ)*((s:ℝ)-(r:ℝ))+3*rankFourthStepConstant S p*(d:ℝ):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let W:=actualRankMartingale S p hp r
  let M:=actualRankMartingale S p hp s
  let N:=actualRankMartingale S p hp (s+d)
  let X:=fun a=>M a-W a
  let Y:=fun a=>N a-M a
  let Z:=fun a=>N a-W a
  let C:=rankSquareCoefficientBound S p
  have hC:0≤C:=(abs_nonneg _).trans (rankSquareCoefficient_bound S p hp default)
  have hM:=actualRankMartingale_natural S hS ρ hρ hρ1 p hp hpos
  have hXL:MemLp X 4 μ:=(actualRankMartingale_memLp4 S hS ρ hρ hρ1 p hp hpos s).sub (actualRankMartingale_memLp4 S hS ρ hρ hρ1 p hp hpos r)
  have hYL:MemLp Y 4 μ:=(actualRankMartingale_memLp4 S hS ρ hρ hρ1 p hp hpos (s+d)).sub (actualRankMartingale_memLp4 S hS ρ hρ hρ1 p hp hpos s)
  have hX:@StronglyMeasurable _ ℝ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) X:=(hM.1 s).sub ((hM.1 r).mono (asepFiniteRangeMarkedNaturalPastMono _ hrs))
  have h0:∀B:Set _,@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B→∫a in B,Y a∂μ=0:=by
    intro B hB
    unfold Y
    rw [integral_sub (hM.2.1 (s+d)).integrableOn (hM.2.1 s).integrableOn,hM.2.2 s (s+d) (le_add_of_nonneg_right (zero_le _)) B hB,sub_self]
  have H:=rankMartingale_weightedSquareGeneral S hS ρ hρ hρ1 p hp hpos s (s+d) (le_add_of_nonneg_right (zero_le _)) X hX hXL
  rw [NNReal.coe_add,add_sub_cancel_left] at H
  have H1:=genericFourthMartingale_step (asepFiniteRangeMarkedNaturalPastLE _ s) μ X Y hX hXL hYL h0 (C*(d:ℝ)) (mul_nonneg hC d.2) H
  have H2:=rankMartingaleIncrement_smallFourth S hS ρ hρ hρ1 p hp hpos s d hd hd1
  have H3:=actualRankMartingale_intervalSecond S hS ρ hρ hρ1 p hp hpos r s hrs
  have E:(fun a=>(X a+Y a)^4)=(fun a=>Z a^4):=by funext a;unfold X Y Z;ring
  rw [E] at H1
  change _≤_ at H1
  exact H1.trans (by nlinarith only [mul_le_mul_of_nonneg_left H3 (by positivity:0≤8*(C*(d:ℝ))), H2])
theorem rankMartingale_intervalFourth (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (r T:NNReal):
    (∫a,(actualRankMartingale S p hp (r+T) a-actualRankMartingale S p hp r a)^4∂pathLaw S ρ hρ hρ1 p hp)≤
      4*(rankSquareCoefficientBound S p)^2*(T:ℝ)^2+3*rankFourthStepConstant S p*(T:ℝ):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let M:=actualRankMartingale S p hp
  let C:=rankSquareCoefficientBound S p
  let K:=rankFourthStepConstant S p
  rcases eq_or_lt_of_le (zero_le T) with hT|hT
  · subst T;simp
  obtain ⟨n,hn⟩:=exists_nat_ge T
  let d:NNReal:=T/((n:NNReal)+1)
  have hnp:0<((n:NNReal)+1):=by positivity
  have hd:0<d:=div_pos hT hnp
  have hd1:d≤1:=by unfold d;apply (div_le_one hnp).mpr;exact hn.trans (by simp)
  have he:((n:NNReal)+1)*d=T:=by unfold d;field_simp
  have H(k:ℕ):(∫a,(M (r+(k:NNReal)*d) a-M r a)^4∂μ)≤4*C^2*((k:ℝ)*(d:ℝ))^2+3*K*((k:ℝ)*(d:ℝ)):=by
    induction k with
    | zero => simp
    | succ k ih =>
      have E:r+((k+1:ℕ):NNReal)*d=r+(k:NNReal)*d+d:=by push_cast;ring
      rw [E]
      have H:=rankMartingale_intervalFourthStep S hS ρ hρ hρ1 p hp hpos r (r+(k:NNReal)*d) d (by simp) hd hd1
      change _≤_ at H
      rw [NNReal.coe_add,add_sub_cancel_left,NNReal.coe_mul,NNReal.coe_natCast] at H
      push_cast
      nlinarith only [ih,H,sq_nonneg (C*(d:ℝ))]
  have HH:=H (n+1)
  rw [Nat.cast_succ,he] at HH
  have he':((n:ℝ)+1)*(d:ℝ)=(T:ℝ):=by exact_mod_cast he
  rw [Nat.cast_succ,he'] at HH
  exact HH
#print axioms actualRankMartingale_intervalSecond
#print axioms rankMartingale_intervalFourthStep
#print axioms rankMartingale_intervalFourth
end
end ASEP1D
