import LLLGramEntry

namespace LLLCharge
noncomputable section

theorem grid_geometric_sum {c : ℝ} (hc : 0<c) :
    (∑' k : ℤ, Real.exp (-(c/4)*(k.natAbs : ℝ))) =
      (1+Real.exp (-c/4))/(1-Real.exp (-c/4)) := by
  let q := Real.exp (-c/4)
  have hq0 : 0<q := Real.exp_pos _
  have hq1 : q<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have Eq (k : ℤ) : Real.exp (-(c/4)*(k.natAbs:ℝ)) = q^k.natAbs := by
    unfold q
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [Eq]
  let f : ℕ⊕ℕ → ℝ := fun k => q^(Equiv.intEquivNatSumNat.symm k).natAbs
  have E : (∑' k : ℤ, q^k.natAbs) = ∑' s : ℕ⊕ℕ, f s :=
    (Equiv.intEquivNatSumNat.symm.tsum_eq (fun k : ℤ => q^k.natAbs)).symm
  rw [E]
  have hgeom := hasSum_geometric_of_lt_one hq0.le hq1
  have h1 : Summable (f ∘ Sum.inl) := hgeom.summable
  have h2 : Summable (f ∘ Sum.inr) := by
    change Summable (fun n : ℕ => q^(n+1))
    simpa [pow_succ] using hgeom.summable.mul_right q
  rw [Summable.tsum_sum h1 h2]
  change (∑' n : ℕ, q^n)+(∑' n : ℕ, q^(n+1)) = _
  simp_rw [pow_succ,tsum_mul_right,hgeom.tsum_eq]
  change (1-q)⁻¹+(1-q)⁻¹*q = (1+q)/(1-q)
  ring

theorem imageGridBound_linear_inv {c : ℝ} (hc : 0<c) :
    imageGridBound c ≤ 2*Real.exp c*(1+4/c) := by
  let q := Real.exp (-c/4)
  have hq0 : 0<q := Real.exp_pos _
  have hq1 : q<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hE : (1-q)⁻¹ ≤ 1+4/c := by
    rw [← one_div]
    apply (div_le_iff₀ (sub_pos.mpr hq1)).mpr
    have H := Real.add_one_le_exp (c/4)
    have J : (1+c/4)*q≤1 := by
      have K := mul_le_mul_of_nonneg_right (show 1+c/4≤Real.exp (c/4) by linarith) hq0.le
      unfold q at K
      rwa [← Real.exp_add,show c/4 + -c/4 = 0 by ring,Real.exp_zero] at K
    have K := mul_le_mul_of_nonneg_left J (show 0≤4/c by positivity)
    have E : (4/c)*(1+c/4)=1+4/c := by field_simp; ring
    rw [← mul_assoc,E,mul_one] at K
    linarith
  unfold imageGridBound
  rw [grid_geometric_sum hc]
  change Real.exp c*((1+q)/(1-q)) ≤ _
  calc
    _ ≤ Real.exp c*(2*(1-q)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (sub_nonneg.mpr hq1.le))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hE (show 0≤2*Real.exp c by positivity)]

#print axioms imageGridBound_linear_inv
end
end LLLCharge
