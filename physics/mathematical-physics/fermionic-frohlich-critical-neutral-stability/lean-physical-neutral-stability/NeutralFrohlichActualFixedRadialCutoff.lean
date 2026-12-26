import NeutralFrohlichActualUnitRadialVectors

/-! A concrete fixed C¹ cutoff, constructed as the normalized primitive
of a continuous tent polynomial. Its exact plateaux and derivative
bounds follow from interval FTC, with no abstract cutoff existence. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace NeutralFrohlichGram

def cutoffA : ℝ := 1/16
def cutoffB : ℝ := 1/4
def cutoffBump (t:ℝ) : ℝ := max 0 ((t-cutoffA)*(cutoffB-t))
def cutoffMass : ℝ := ∫ t in cutoffA..cutoffB,cutoffBump t
def actualUnitCutoff (t:ℝ) : ℝ := (∫ y in t..cutoffB,cutoffBump y)/cutoffMass

lemma cutoffA_lt_B : cutoffA<cutoffB := by norm_num [cutoffA,cutoffB]
lemma cutoff_bump_continuous : Continuous cutoffBump := by unfold cutoffBump;fun_prop
lemma cutoff_bump_nonneg (t:ℝ) : 0≤cutoffBump t:=le_max_left _ _
lemma cutoff_bump_le_one (t:ℝ) : cutoffBump t≤1 := by
  unfold cutoffBump cutoffA cutoffB
  apply max_le (by norm_num)
  nlinarith only [sq_nonneg (t-(5/32:ℝ))]
lemma cutoff_bump_before (t:ℝ) (ht:t≤cutoffA) : cutoffBump t=0 := by
  exact max_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr (ht.trans cutoffA_lt_B.le)))
lemma cutoff_bump_after (t:ℝ) (ht:cutoffB≤t) : cutoffBump t=0 := by
  exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (cutoffA_lt_B.le.trans ht)) (sub_nonpos.mpr ht))

lemma cutoff_mass_exact : cutoffMass=(cutoffB-cutoffA)^3/6 := by
  let F (t:ℝ):= (cutoffB-cutoffA)*(t-cutoffA)^2/2-(t-cutoffA)^3/3
  have hF (t:ℝ):HasDerivAt F ((t-cutoffA)*(cutoffB-t)) t := by
    unfold F
    convert ((((hasDerivAt_id t).sub_const cutoffA).pow 2).const_mul (cutoffB-cutoffA)).div_const 2 |>.sub
      ((((hasDerivAt_id t).sub_const cutoffA).pow 3).div_const 3) using 1
    <;> simp only [id_eq,Nat.cast_ofNat] <;> ring
  unfold cutoffMass
  rw [intervalIntegral.integral_congr (show EqOn cutoffBump (fun t => (t-cutoffA)*(cutoffB-t)) (uIcc cutoffA cutoffB) from by
    intro t ht
    rw [uIcc_of_le cutoffA_lt_B.le] at ht
    exact max_eq_right (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)))]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hF t) ((by fun_prop : Continuous (fun t : ℝ=> (t-cutoffA)*(cutoffB-t))).intervalIntegrable cutoffA cutoffB)]
  unfold F
  ring

lemma cutoff_mass_pos : 0<cutoffMass := by rw [cutoff_mass_exact];exact div_pos (pow_pos (sub_pos.mpr cutoffA_lt_B) _) (by norm_num)

lemma actual_unit_cutoff_bump_derivative (t:ℝ) :
    HasDerivAt actualUnitCutoff (-cutoffBump t/cutoffMass) t := by
  have h:HasDerivAt (fun u=>∫ x in u..cutoffB,cutoffBump x) (-cutoffBump t) t :=
    intervalIntegral.integral_hasDerivAt_left
      (cutoff_bump_continuous.intervalIntegrable t cutoffB)
      cutoff_bump_continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      cutoff_bump_continuous.continuousAt
  exact h.div_const cutoffMass

theorem actual_unit_cutoff_contDiff : ContDiff ℝ 1 actualUnitCutoff := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t=>(actual_unit_cutoff_bump_derivative t).differentiableAt,?_⟩
  rw [show deriv actualUnitCutoff = (fun t=> - cutoffBump t/cutoffMass) from funext fun t=>(actual_unit_cutoff_bump_derivative t).deriv]
  exact cutoff_bump_continuous.neg.div_const _

theorem actual_unit_cutoff_left (t:ℝ) (ht:t≤cutoffA) : actualUnitCutoff t=1 := by
  have hzero:(∫ x in t..cutoffA,cutoffBump x)=0 := by
    rw [intervalIntegral.integral_congr (show EqOn cutoffBump (fun _=>0:ℝ→ℝ) (uIcc t cutoffA) from by
      intro x hx
      rw [uIcc_of_le ht] at hx
      exact cutoff_bump_before x hx.2)]
    simp
  have h := intervalIntegral.integral_add_adjacent_intervals
    (cutoff_bump_continuous.intervalIntegrable (μ:=volume) t cutoffA)
    (cutoff_bump_continuous.intervalIntegrable cutoffA cutoffB)
  rw [hzero,zero_add] at h
  unfold actualUnitCutoff
  rw [←h]
  exact div_self cutoff_mass_pos.ne'

theorem actual_unit_cutoff_right (t:ℝ) (ht:cutoffB≤t) : actualUnitCutoff t=0 := by
  unfold actualUnitCutoff
  rw [intervalIntegral.integral_congr (show EqOn cutoffBump (fun _=>0:ℝ→ℝ) (uIcc t cutoffB) from by
    intro x hx
    rw [uIcc_comm,uIcc_of_le ht] at hx
    exact cutoff_bump_after x hx.1)]
  simp

theorem actual_unit_cutoff_between (t:ℝ) : 0≤actualUnitCutoff t ∧ actualUnitCutoff t≤1 := by
  by_cases ha:t≤cutoffA
  · rw [actual_unit_cutoff_left t ha]
    norm_num
  by_cases hb:cutoffB≤t
  · rw [actual_unit_cutoff_right t hb]
    norm_num
  have ht1:cutoffA≤t:=le_of_lt (lt_of_not_ge ha)
  have ht2:t≤cutoffB:=le_of_lt (lt_of_not_ge hb)
  unfold actualUnitCutoff
  have h1:=intervalIntegral.integral_nonneg_of_forall (μ:=volume) ht1 cutoff_bump_nonneg
  have h2:=intervalIntegral.integral_nonneg_of_forall (μ:=volume) ht2 cutoff_bump_nonneg
  have h:=intervalIntegral.integral_add_adjacent_intervals (cutoff_bump_continuous.intervalIntegrable (μ:=volume) cutoffA t)
    (cutoff_bump_continuous.intervalIntegrable t cutoffB)
  refine ⟨div_nonneg h2 cutoff_mass_pos.le,(div_le_iff₀ cutoff_mass_pos).2 ?_⟩
  rw [one_mul]
  unfold cutoffMass
  linarith only [h,h1]

theorem actual_unit_cutoff_deriv_bounded (t:ℝ) : |deriv actualUnitCutoff t|≤cutoffMass⁻¹ := by
  rw [(actual_unit_cutoff_bump_derivative t).deriv,abs_div,abs_neg,
    abs_of_nonneg (cutoff_bump_nonneg t),abs_of_nonneg cutoff_mass_pos.le]
  exact (div_le_div_of_nonneg_right (cutoff_bump_le_one t) cutoff_mass_pos.le).trans_eq (one_div _)

theorem actual_unit_cutoff_properties :
    ContDiff ℝ 1 actualUnitCutoff ∧
    (∀ t<(1/16:ℝ),actualUnitCutoff t=1) ∧
    (∀ t>(1/4:ℝ),actualUnitCutoff t=0) ∧
    (∀ t,|actualUnitCutoff t|≤1) ∧
    0≤cutoffMass⁻¹ ∧ (∀ t,|deriv actualUnitCutoff t|≤cutoffMass⁻¹) := by
  refine ⟨actual_unit_cutoff_contDiff,fun t ht=>actual_unit_cutoff_left t ht.le,
    fun t ht=>actual_unit_cutoff_right t ht.le,fun t=>?_,inv_nonneg.mpr cutoff_mass_pos.le,actual_unit_cutoff_deriv_bounded⟩
  rw [abs_of_nonneg (actual_unit_cutoff_between t).1]
  exact (actual_unit_cutoff_between t).2

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.cutoff_mass_exact
#print axioms NeutralFrohlichGram.actual_unit_cutoff_contDiff
#print axioms NeutralFrohlichGram.actual_unit_cutoff_left
#print axioms NeutralFrohlichGram.actual_unit_cutoff_right
#print axioms NeutralFrohlichGram.actual_unit_cutoff_between
#print axioms NeutralFrohlichGram.actual_unit_cutoff_deriv_bounded
#print axioms NeutralFrohlichGram.actual_unit_cutoff_properties
