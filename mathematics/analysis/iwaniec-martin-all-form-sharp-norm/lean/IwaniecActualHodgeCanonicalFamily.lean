import IwaniecActualHodgeAllExponentOperator
set_option maxHeartbeats 2900000
noncomputable section
open MeasureTheory Filter Set Complex Real
open scoped ENNReal SchwartzMap
namespace IwaniecMartin
variable (m:ℕ)
local notation "I" => Fin (m+2)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
variable (r:ℝ≥0∞) [Fact (1≤r)] (hr:1<r) (hrt:r≠⊤)
local notation "L" => Lp W r (volume:Measure V)

include hr hrt

theorem actual_Hodge_real_exponent_gt_one : 1<r.toReal := by
  have h:((1:ℝ≥0∞).toReal)<r.toReal:=(ENNReal.toReal_lt_toReal ENNReal.one_ne_top hrt).mpr hr
  simpa using h

def actualHodgeLpCanonical : L→L[ℂ]L :=
  Classical.choose (actual_Hodge_all_exponent_operator_exists m r.toReal
    (actual_Hodge_real_exponent_gt_one r hr hrt) r (ENNReal.ofReal_toReal hrt).symm)

theorem actual_Hodge_canonical_agreement : ActualHodgeAgreement r (actualHodgeLpCanonical m r hr hrt) :=
  (Classical.choose_spec (actual_Hodge_all_exponent_operator_exists m r.toReal
    (actual_Hodge_real_exponent_gt_one r hr hrt) r (ENNReal.ofReal_toReal hrt).symm)).1

theorem actual_Hodge_canonical_sharp : ‖actualHodgeLpCanonical m r hr hrt‖=actualHodgeSharpConstant r.toReal :=
  (Classical.choose_spec (actual_Hodge_all_exponent_operator_exists m r.toReal
    (actual_Hodge_real_exponent_gt_one r hr hrt) r (ENNReal.ofReal_toReal hrt).symm)).2.1

theorem actual_Hodge_canonical_degree_real_witness (k:ℕ) (hk:k≤m) (C:ℝ)
    (hC0:0≤C) (hC:C<actualHodgeSharpConstant r.toReal) :
    ∃ f:L,f∈actualRealDegreeLp r (k+1) ∧ 0<‖f‖ ∧ C*‖f‖<‖actualHodgeLpCanonical m r hr hrt f‖ :=
  (Classical.choose_spec (actual_Hodge_all_exponent_operator_exists m r.toReal
    (actual_Hodge_real_exponent_gt_one r hr hrt) r (ENNReal.ofReal_toReal hrt).symm)).2.2 k hk C hC0 hC

theorem actual_Hodge_canonical_intersection (s:ℝ≥0∞) [Fact (1≤s)] (hs:1<s) (hst:s≠⊤)
    (f:V→W) (hf:MemLp f r volume) (hg:MemLp f s volume) :
    actualHodgeLpCanonical m r hr hrt (hf.toLp f)=ᵐ[volume] actualHodgeLpCanonical m s hs hst (hg.toLp f) :=
  actual_Hodge_Lp_cross_exponent_of_agreement r hrt _ (actual_Hodge_canonical_agreement m r hr hrt)
    s hst _ (actual_Hodge_canonical_agreement m s hs hst) f hf hg

omit hr hrt in

theorem actual_Hodge_canonical_L2 (f:Lp W 2 (volume:Measure V)) :
    actualHodgeLpCanonical m 2 (by norm_num) (by simp) f = actualHodgeL2 f := by
  have hA: ActualHodgeAgreement 2 (actualHodgeL2 (n:=m+1)).toLinearIsometry.toContinuousLinearMap :=
    fun _=>Filter.EventuallyEq.rfl
  have h:=actual_Hodge_Lp_cross_exponent_of_agreement 2 (by simp) _
    (actual_Hodge_canonical_agreement m 2 (by norm_num) (by simp))
    2 (by simp) _ hA (f:V→W) (Lp.memLp f) (Lp.memLp f)
  rw [Lp.toLp_coeFn] at h
  exact Lp.ext h

#print axioms IwaniecMartin.actualHodgeLpCanonical
#print axioms IwaniecMartin.actual_Hodge_canonical_agreement
#print axioms IwaniecMartin.actual_Hodge_canonical_sharp
#print axioms IwaniecMartin.actual_Hodge_canonical_degree_real_witness
#print axioms IwaniecMartin.actual_Hodge_canonical_intersection
#print axioms IwaniecMartin.actual_Hodge_canonical_L2
end IwaniecMartin
