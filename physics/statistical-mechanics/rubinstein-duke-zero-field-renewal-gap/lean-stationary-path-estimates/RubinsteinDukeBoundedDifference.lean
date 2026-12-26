import RubinsteinDukeProductConcentration

open Finset
open scoped BigOperators
namespace RubinsteinDuke
section Partial
variable {ι : Type*} [DecidableEq ι]

/-- Uniform finite product bounded-differences moment estimate, with no appeal to a
probabilistic independence theorem. The product law is the explicitly summed
Bernoulli subset law. -/
theorem rd_partial_bounded_difference_mgf (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (c t : ℝ) (hc : 0 ≤ c) (ht : |t| * c ≤ 1)
    (R : Finset ι) (F : Finset ι → ℝ)
    (hF : ∀ i T, |F (insert i T)-F T| ≤ c) :
    rdPartialExpectation ρ R (fun T => Real.exp (t*(F T-rdPartialExpectation ρ R F))) ≤
      Real.exp ((R.card:ℝ)*t^2*c^2) := by
  induction R using Finset.induction_on generalizing F with
  | empty => simp [rdPartialExpectation_empty]
  | insert i R hi ih =>
    let F₁ := fun T => F (insert i T)
    let m₀ := rdPartialExpectation ρ R F
    let m₁ := rdPartialExpectation ρ R F₁
    let m := (1-ρ)*m₀+ρ*m₁
    have hF₁ (j : ι) (T : Finset ι) : |F₁ (insert j T)-F₁ T| ≤ c := by
      change |F (insert i (insert j T))-F (insert i T)| ≤ c
      rw [Finset.insert_comm i j]
      exact hF j (insert i T)
    have hm : rdPartialExpectation ρ (insert i R) F = m :=
      rdPartialExpectation_insert ρ R i hi F
    rw [hm,rdPartialExpectation_insert ρ R i hi]
    change (1-ρ)*rdPartialExpectation ρ R (fun T => Real.exp (t*(F T-m))) +
      ρ*rdPartialExpectation ρ R (fun T => Real.exp (t*(F₁ T-m))) ≤ _
    have hfactor (G : Finset ι → ℝ) (m' : ℝ) :
        rdPartialExpectation ρ R (fun T => Real.exp (t*(G T-m))) =
          Real.exp (t*(m'-m))*rdPartialExpectation ρ R (fun T => Real.exp (t*(G T-m'))) := by
      have h : (fun T => Real.exp (t*(G T-m))) =
          Real.exp (t*(m'-m)) • (fun T => Real.exp (t*(G T-m'))) := by
        funext T
        rw [Pi.smul_apply,smul_eq_mul,← Real.exp_add]
        congr 1
        ring
      rw [h,map_smul,smul_eq_mul]
    rw [hfactor F m₀,hfactor F₁ m₁]
    have h0 : rdPartialExpectation ρ R (fun T => Real.exp (t*(F T-m₀))) ≤
      Real.exp ((R.card:ℝ)*t^2*c^2) := ih F hF
    have h1 : rdPartialExpectation ρ R (fun T => Real.exp (t*(F₁ T-m₁))) ≤
      Real.exp ((R.card:ℝ)*t^2*c^2) := ih F₁ hF₁
    have hdelta : |m₀-m₁| ≤ c := by
      rw [abs_sub_comm m₀ m₁]
      exact rdPartialExpectation_abs_insert_delta ρ hρ hρ' R i F c (hF i)
    have hlocal := rd_two_point_mgf ρ m₀ m₁ c t hρ hρ' hc ht hdelta
    calc
      _ ≤ (1-ρ)*(Real.exp (t*(m₀-m))*Real.exp ((R.card:ℝ)*t^2*c^2)) +
        ρ*(Real.exp (t*(m₁-m))*Real.exp ((R.card:ℝ)*t^2*c^2)) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le)
          (sub_nonneg.mpr hρ')) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) hρ)
      _ = Real.exp ((R.card:ℝ)*t^2*c^2)*((1-ρ)*Real.exp (t*(m₀-m))+ρ*Real.exp (t*(m₁-m))) := by ring
      _ ≤ Real.exp ((R.card:ℝ)*t^2*c^2)*Real.exp (t^2*c^2) :=
        mul_le_mul_of_nonneg_left hlocal (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add,Finset.card_insert_of_notMem hi]; push_cast; congr 1;ring

end Partial

section Full
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rd_product_bounded_difference_mgf (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (c t : ℝ) (hc : 0 ≤ c) (ht : |t| * c ≤ 1)
    (F : Finset ι → ℝ) (hF : ∀ i T, |F (insert i T)-F T| ≤ c) :
    rdExpectation ρ (fun T => Real.exp (t*(F T-rdExpectation ρ F))) ≤
      Real.exp ((Fintype.card ι:ℝ)*t^2*c^2) := by
  have h := rd_partial_bounded_difference_mgf ρ hρ hρ' c t hc ht (Finset.univ : Finset ι) F hF
  simpa only [rdPartialExpectation_univ,Finset.card_univ] using h

/-- Direct two-sided finite product probability bound for any coordinate bounded-difference
observable. The threshold and exponential parameter are explicit. -/
theorem rd_product_bounded_difference_tail (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (c t u : ℝ) (hc : 0 ≤ c) (ht0 : 0 ≤ t) (ht : t*c ≤ 1)
    (F : Finset ι → ℝ) (hF : ∀ i T, |F (insert i T)-F T| ≤ c) :
    rdExpectation ρ (fun T => if u ≤ |F T-rdExpectation ρ F| then 1 else 0) ≤
      2*Real.exp ((Fintype.card ι:ℝ)*t^2*c^2-t*u) := by
  classical
  let m := rdExpectation ρ F
  have hpos := rd_product_bounded_difference_mgf ρ hρ hρ' c t hc (by simpa [abs_of_nonneg ht0] using ht) F hF
  have hneg := rd_product_bounded_difference_mgf ρ hρ hρ' c (-t) hc (by simpa [abs_of_nonneg ht0] using ht) F hF
  let g := fun T : Finset ι => Real.exp (-t*u)*(Real.exp (t*(F T-m))+Real.exp ((-t)*(F T-m)))
  have hpoint (T : Finset ι) :
      (if u ≤ |F T-m| then (1:ℝ) else 0) ≤ g T := by
    unfold g
    by_cases hb : u ≤ |F T-m|
    · rw [if_pos hb,mul_add,← Real.exp_add,← Real.exp_add]
      by_cases hh : 0 ≤ F T-m
      · rw [abs_of_nonneg hh] at hb
        have hp : 0 ≤ -t*u+t*(F T-m) := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hb)]
        exact (Real.one_le_exp hp).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      · rw [abs_of_neg (lt_of_not_ge hh)] at hb
        have hp : 0 ≤ -t*u+(-t)*(F T-m) := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hb)]
        exact (Real.one_le_exp hp).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · rw [if_neg hb]
      positivity
  have hb := rdExpectation_mono ρ hρ hρ' (fun T => if u ≤ |F T-m| then 1 else 0) g hpoint
  have hg : g = Real.exp (-t*u) • ((fun T => Real.exp (t*(F T-m)))+(fun T => Real.exp ((-t)*(F T-m)))) := by
    funext T
    rfl
  rw [hg,map_smul,map_add,smul_eq_mul] at hb
  calc
    _ ≤ _ := hb
    _ ≤ Real.exp (-t*u)*(Real.exp ((Fintype.card ι:ℝ)*t^2*c^2)+
      Real.exp ((Fintype.card ι:ℝ)*t^2*c^2)) := by
        have hneg' : rdExpectation ρ (fun T => Real.exp ((-t)*(F T-m))) ≤
          Real.exp ((Fintype.card ι:ℝ)*t^2*c^2) := by simpa only [neg_sq] using hneg
        exact mul_le_mul_of_nonneg_left (add_le_add hpos hneg') (Real.exp_pos _).le
    _ = _ := by rw [← two_mul,← mul_assoc,mul_comm (Real.exp (-t*u)) 2,mul_assoc,← Real.exp_add]; congr 2; ring

end Full

end RubinsteinDuke

#print axioms RubinsteinDuke.rd_partial_bounded_difference_mgf
#print axioms RubinsteinDuke.rd_product_bounded_difference_mgf
#print axioms RubinsteinDuke.rd_product_bounded_difference_tail
