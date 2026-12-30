import ASEP1DRankMartingaleIncrementFourth
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2400000
def rankFourthStepConstant (S:Finset ℤ) (p:ℤ→ℝ):ℝ:=
  let A:=fourthLinearConstant (rankStepBound S)*(rankStepRateBound S p+rankTaylorErrorConstant S p)
  8*(A*Real.exp A+(rankDriftBound S p)^4)
theorem rankMartingaleIncrement_smallFourth (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (s d:NNReal) (hd:0<d) (hd1:d≤1):
    (∫a,(actualRankMartingale S p hp (s+d) a-actualRankMartingale S p hp s a)^4∂pathLaw S ρ hρ hρ1 p hp)≤
      rankFourthStepConstant S p*(d:ℝ):=by
  have H:=(actualRankMartingaleIncrement_fourthIntegrable S hS ρ hρ hρ1 p hp hpos s (s+d) (lt_add_of_pos_right _ hd)).2
  let A:=fourthLinearConstant (rankStepBound S)*(rankStepRateBound S p+rankTaylorErrorConstant S p)
  have hB:0≤rankStepBound S:=(abs_nonneg _).trans (rankStepTest_bound S (default:ASEPFiniteRangeMarkedState (embeddedSupport S)) default)
  have hK:0≤fourthLinearConstant (rankStepBound S):=by unfold fourthLinearConstant;positivity
  have hR:=rankStepRateBound_nonneg S p hp
  have hE:=rankTaylorErrorConstant_nonneg S p
  have hD:0≤rankDriftBound S p:=(abs_nonneg _).trans (rankDrift_bound S p hp default)
  have hA:0≤A:=mul_nonneg hK (add_nonneg hR hE)
  have hd1':(d:ℝ)≤1:=by exact_mod_cast hd1
  have hD0:0≤(d:ℝ):=d.2
  have hX:0≤fourthLinearConstant (rankStepBound S)*rankMeshUniformMoment S p s (s+d):=by
    unfold rankMeshUniformMoment
    rw [NNReal.coe_add,add_sub_cancel_left]
    positivity
  have hX1:fourthLinearConstant (rankStepBound S)*rankMeshUniformMoment S p s (s+d)≤A*(d:ℝ):=by
    unfold rankMeshUniformMoment A
    rw [NNReal.coe_add,add_sub_cancel_left]
    have HH:=mul_le_mul_of_nonneg_left hd1' hE
    have H2:=mul_le_mul_of_nonneg_left (add_le_add_left HH (rankStepRateBound S p)) (mul_nonneg hK hD0)
    nlinarith only [H2]
  have hX2:fourthLinearConstant (rankStepBound S)*rankMeshUniformMoment S p s (s+d)≤A:=hX1.trans (by simpa using mul_le_mul_of_nonneg_left hd1' hA)
  have hExp:Real.exp (fourthLinearConstant (rankStepBound S)*rankMeshUniformMoment S p s (s+d))-1≤A*(d:ℝ)*Real.exp A:=
    (exp_sub_one_small _ _ hX hX2).trans (mul_le_mul_of_nonneg_right hX1 (Real.exp_nonneg _))
  have hDrift:(rankDriftBound S p*((s+d:NNReal):ℝ)-(0:ℝ))^4=(rankDriftBound S p*((s+d:NNReal):ℝ))^4:=by ring
  rw [NNReal.coe_add,add_sub_cancel_left] at H
  have hd4:(d:ℝ)^4≤(d:ℝ):=by
    have H2:(d:ℝ)^2≤(d:ℝ):=by nlinarith [mul_nonneg (sub_nonneg.mpr hd1') hD0]
    have H4:=mul_le_mul H2 H2 (sq_nonneg (d:ℝ)) hD0
    nlinarith only [H2,H4]
  have hPow:(rankDriftBound S p*(d:ℝ))^4≤(rankDriftBound S p)^4*(d:ℝ):=by rw [mul_pow];exact mul_le_mul_of_nonneg_left hd4 (by positivity)
  unfold rankFourthStepConstant
  change _≤8*(A*Real.exp A+(rankDriftBound S p)^4)*(d:ℝ)
  nlinarith only [H,hExp,hPow]
#print axioms rankMartingaleIncrement_smallFourth
end
end ASEP1D
