import ASEP1DLineJumpHilbertEnergy
import ASEP1DRankCorrectionZeroEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem markedRankLocal_far (η:ℤ→Bool) (u z:ℤ) (h:|z| < |u|):markedRankLocal η u z=0:=by
  unfold markedRankLocal
  split_ifs with hg
  · have h0:u≠0:=by intro he;subst u;rw [abs_zero] at h;linarith [abs_nonneg z]
    have hZ:=abs_le.mp (le_refl |z|)
    unfold ordinaryRankIncrement
    rw [if_neg (Ne.symm h0)]
    unfold jumpCurrent leftIndicator
    by_cases hu:0≤u
    · rw [abs_of_nonneg hu] at h
      rw [if_neg (by omega : ¬u≤0),if_neg (by omega : ¬u+z≤0)]
      norm_num
    · rw [abs_of_nonpos (by omega:u≤0)] at h
      rw [if_pos (by omega : u≤0),if_pos (by omega : u+z≤0)]
      norm_num
  · rfl
def rankRawArrow (p:ℤ→ℝ) (u z:ℤ) (η:ℤ→Bool):ℝ:=Real.sqrt (p z)*markedRankLocal η u z
theorem rankRawArrow_memLp (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (u z:ℤ):
    MemLp (rankRawArrow p u z) 2 (palmMeasure ρ hρ hρ1):=by
  haveI:IsProbabilityMeasure (palmMeasure ρ hρ hρ1):=palmMeasure_probability ρ hρ hρ1
  apply MemLp.of_bound (measurable_const.mul (markedRankLocal_measurable u z)).stronglyMeasurable.aestronglyMeasurable (Real.sqrt (p z)*localRankJumpBound u z)
  apply Eventually.of_forall;intro η
  rw [Real.norm_eq_abs]
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (markedRankLocal_bound η u z) (Real.sqrt_nonneg _)
def rankRawArrowCoord (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (u z:ℤ):LineL2 ρ hρ hρ1:=
  (rankRawArrow_memLp ρ hρ hρ1 p u z).toLp _
theorem rankRawArrowCoord_far (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (u z:ℤ) (h:|z| < |u|):
    rankRawArrowCoord ρ hρ hρ1 p u z=0:=by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (rankRawArrow_memLp ρ hρ hρ1 p u z),Lp.coeFn_zero ℝ 2 (palmMeasure ρ hρ hρ1)] with η hη h0
  change rankRawArrowCoord ρ hρ hρ1 p u z η=_ at hη
  rw [hη,h0,rankRawArrow,markedRankLocal_far η u z h,mul_zero];rfl
def rankRawArrowVector (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ) (L:ℤ) (hZ:∀z∈S,|z|≤L):LineJumpL2 ρ hρ hρ1 S:=by
  let X:=fun e:S×ℤ=>rankRawArrowCoord ρ hρ hρ1 p e.2 e.1
  have H:∀e∉(Finset.univ.product (Finset.Icc (-L) L) :Finset (S×ℤ)),X e=0:=by
    intro e he
    have hFar:L< |e.2|:=by
      by_contra! H
      exact he (Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_Icc.mpr (abs_le.mp H)⟩)
    exact rankRawArrowCoord_far ρ hρ hρ1 p e.2 e.1 ((hZ _ e.1.property).trans_lt hFar)
  refine ⟨X,memℓp_gen ?_⟩
  apply summable_of_ne_finset_zero (s:=Finset.univ.product (Finset.Icc (-L) L))
  intro e he
  rw [H e he,norm_zero,ENNReal.toReal_ofNat]
  norm_num
#print axioms markedRankLocal_far
#print axioms rankRawArrow_memLp
#print axioms rankRawArrowCoord_far
#print axioms rankRawArrowVector
end
end ASEP1D
