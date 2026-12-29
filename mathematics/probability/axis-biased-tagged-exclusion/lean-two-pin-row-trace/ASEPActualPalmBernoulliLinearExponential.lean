import ASEPActualDegreeOneQuantitativeMass
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualExpSmallUpper (x:ℝ) (hx:|x|≤1):Real.exp x≤1+x+x^2:=by
  have H:=Real.exp_bound hx (n:=2) (by norm_num)
  norm_num [Finset.sum_range_succ] at H
  have h:=le_abs_self (Real.exp x-(1+x))
  nlinarith

theorem actualPalmBernoulliCenteredAbs (ρ s:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (hs:0<s) (a:Bool):
    |actualBulkCentered ρ s a|≤1/s:=by
  cases a <;> simp [actualBulkCentered,actualBulkOccupancy,abs_div,abs_of_pos hs] <;>
    rw [←one_div] <;> apply (div_le_div_iff_of_pos_right hs).mpr <;>
    rw [abs_le] <;> constructor <;> linarith

theorem actualPalmBernoulliOneExponential (ρ s x:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (hx:|x|≤s):
    (∑a:Bool,actualBulkBernoulliWeight ρ a*Real.exp (x*actualBulkCentered ρ s a))≤Real.exp (x^2):=by
  have hA:∀a:Bool,|x*actualBulkCentered ρ s a|≤1:=by
    intro a
    rw [abs_mul]
    exact (mul_le_mul hx (actualPalmBernoulliCenteredAbs ρ s hρ hρ1 hs a) (abs_nonneg _) hs.le).trans_eq (by field_simp)
  calc
    _≤∑a:Bool,actualBulkBernoulliWeight ρ a*(1+x*actualBulkCentered ρ s a+(x*actualBulkCentered ρ s a)^2):=by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left (actualExpSmallUpper _ (hA a))
      cases a <;> simp [actualBulkBernoulliWeight] <;> linarith
    _=1+x^2:=by
      simp [actualBulkBernoulliWeight,actualBulkCentered,actualBulkOccupancy]
      field_simp
      nlinarith only [hχ]
    _≤_:=by simpa [add_comm] using Real.add_one_le_exp (x^2)

theorem actualPalmBernoulliProductExponential {ι:Type*} [Fintype ι] (ρ s:ℝ)
    (hρ:0≤ρ) (hρ1:ρ≤1) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (x:ι→ℝ) (hx:∀i,|x i|≤s):
    (∑ a:ι→Bool,actualBernoulliProductWeight ρ a*Real.exp (∑i,x i*actualBulkCentered ρ s (a i)))≤
      Real.exp (∑i,(x i)^2):=by
  unfold actualBernoulliProductWeight
  simp_rw [Real.exp_sum,←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (f:=fun i:ι=>fun a:Bool=>actualBulkBernoulliWeight ρ a*Real.exp (x i*actualBulkCentered ρ s a))]
  apply Finset.prod_le_prod
  · intro i _
    apply Finset.sum_nonneg
    intro a _
    apply mul_nonneg _ (Real.exp_pos _).le
    cases a <;> simp [actualBulkBernoulliWeight] <;> linarith
  · intro i _
    exact actualPalmBernoulliOneExponential ρ s (x i) hρ hρ1 hs hχ (hx i)

#print axioms actualExpSmallUpper
#print axioms actualPalmBernoulliCenteredAbs
#print axioms actualPalmBernoulliOneExponential
#print axioms actualPalmBernoulliProductExponential
end
end ASEPTwoPin
