import FA1FFrontUniformization
open scoped BigOperators
noncomputable section
namespace FA1FFront

lemma frontGenerator_bound (m : ℕ) (q : ℝ) (f : State→ℝ) {C : ℝ}
    (hq : 0≤q) (hp : q≤1) (hC : 0≤C) (hf : ∀ x,|f x|≤C) (x : State) :
    |frontGenerator m q f x|≤2*C*(m+1:ℝ) := by
  have hm : 0≤1-q := sub_nonneg.mpr hp
  have H (y : State) : |f y-f x|≤2*C :=
    (abs_sub _ _).trans ((add_le_add (hf y) (hf x)).trans_eq (by ring))
  let z (i : ℕ) := if legal x i then
    q*(f (legalRefresh x i true)-f x)+(1-q)*(f (legalRefresh x i false)-f x) else 0
  have B (i : ℕ) : |z i| ≤ 2*C := by
    unfold z
    split
    · have K1 := mul_le_mul_of_nonneg_left (H (legalRefresh x i true)) hq
      have K2 := mul_le_mul_of_nonneg_left (H (legalRefresh x i false)) hm
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg hq,abs_of_nonneg hm]
      exact (add_le_add K1 K2).trans_eq (by ring)
    · simpa using mul_nonneg zero_le_two hC
  have Hb : |∑ i ∈ Finset.range m,z i| ≤ (m:ℝ)*(2*C) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.range m) (fun i _=>B i)
  have Hp : |q*(f (push x)-f x)|≤q*(2*C) := by
    rw [abs_mul,abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (H _) hq
  have Hm : |(1-q)*(if x 0 then f (pop x)-f x else 0)|≤(1-q)*(2*C) := by
    rw [abs_mul,abs_of_nonneg hm]
    apply mul_le_mul_of_nonneg_left _ hm
    split
    · exact H _
    · simpa using mul_nonneg zero_le_two hC
  change |((∑ i ∈ Finset.range m,z i)+q*(f (push x)-f x))+(1-q)*(if x 0 then f (pop x)-f x else 0)|≤_
  exact (abs_add_le _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add Hb Hp)) Hm).trans_eq (by ring))

lemma cylinderPower_factorial_bound (q : ℝ) (m k : ℕ) (f : State→ℝ) {C : ℝ}
    (hq : 0≤q) (hQ : q≤1) (hC : 0≤C) (hf : ∀ x,|f x|≤C) (x : State) :
    |cylinderPower q m f k x| ≤ C*2^k*((m+k).factorial:ℝ)/(m.factorial:ℝ) := by
  induction k generalizing x with
  | zero =>
    simp only [cylinderPower,pow_zero,Nat.add_zero,mul_one]
    rw [mul_div_cancel_right₀ _ (by positivity : (m.factorial:ℝ)≠0)]
    exact hf x
  | succ k ih =>
    simp only [cylinderPower]
    have hP : 0≤C*2^k*((m+k).factorial:ℝ)/(m.factorial:ℝ) := by positivity
    apply (frontGenerator_bound (m+k) q _ hq hQ hP ih x).trans_eq
    simp only [Nat.add_zero,Nat.add_succ,Nat.factorial_succ,pow_succ]
    push_cast
    ring

end FA1FFront
