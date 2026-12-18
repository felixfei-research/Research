import LLLPhysicalAlias

namespace LLLCharge
noncomputable section

def gridTerm (c L x : ℝ) (j : ℤ) : ℝ :=
  Real.exp (-c*(x+(j : ℝ)*L)^2)

theorem alias_term_bound {c L x : ℝ} (hc : 0<c) (hL : 1≤L) (hx : |x|≤L/2) (j : ℤ) :
    gridTerm c L x j ≤ Real.exp c * Real.exp (-(c/4)*(j.natAbs : ℝ)) := by
  unfold gridTerm
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  by_cases hj : j=0
  · subst j
    simp
    nlinarith [sq_nonneg x]
  have h1 : 1 ≤ (j.natAbs : ℝ) := by exact_mod_cast (Int.natAbs_pos.mpr hj)
  have h2 : (j.natAbs : ℝ)/2 ≤ |x+(j : ℝ)*L| := by
    have hs : |(j : ℝ)*L| ≤ |x+(j : ℝ)*L| + |x| := by
      simpa [add_sub_cancel_left] using abs_sub (x+(j : ℝ)*L) x
    rw [abs_mul, abs_of_nonneg (by linarith : 0≤L)] at hs
    have hab : |(j : ℝ)| = (j.natAbs : ℝ) := by rw [Int.cast_natAbs, Int.cast_abs]
    rw [hab] at hs
    have H := mul_nonneg (show 0 ≤ (j.natAbs : ℝ)-1 by linarith) (show 0≤L-1 by linarith)
    nlinarith
  have hb : (j.natAbs : ℝ) / 4 ≤ (x+(j : ℝ)*L)^2 := by
    have H := mul_nonneg (show 0 ≤ |x+(j : ℝ)*L|-(j.natAbs : ℝ)/2 by linarith)
      (show 0 ≤ |x+(j : ℝ)*L|+(j.natAbs : ℝ)/2 by positivity)
    rw [← sq_abs (x+(j : ℝ)*L)]
    nlinarith [mul_nonneg (show 0 ≤ (j.natAbs : ℝ) by positivity)
      (show 0 ≤ (j.natAbs : ℝ)-1 by linarith)]
  have H := mul_le_mul_of_nonneg_left hb hc.le
  nlinarith

theorem alias_majorant_summable {c : ℝ} (hc : 0<c) :
    Summable fun j : ℤ => Real.exp (-(c/4)*(j.natAbs : ℝ)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have H : Summable fun j : ℕ => Real.exp (-(c/4)*(j : ℝ)) := by
    simpa [mul_comm, mul_left_comm, mul_assoc, neg_mul] using
      (Real.summable_pow_mul_exp_neg_nat_mul 0 (r := c/4) (by positivity))
  exact ⟨by simpa using H, by simpa using H⟩

theorem alias_uniform_sum {c : ℝ} (hc : 0<c) :
    ∃ C : ℝ, ∀ L x : ℝ, 1≤L → |x|≤L/2 →
      Summable (gridTerm c L x) ∧ (∑' j, gridTerm c L x j) ≤ C := by
  refine ⟨Real.exp c * (∑' j : ℤ, Real.exp (-(c/4)*(j.natAbs : ℝ))), ?_⟩
  intro L x hL hx
  have HS := (alias_majorant_summable hc).mul_left (Real.exp c)
  have H (j : ℤ) := alias_term_bound hc hL hx j
  have H' := Summable.of_nonneg_of_le (fun j => (Real.exp_pos _).le) H HS
  refine ⟨H', ?_⟩
  rw [← tsum_mul_left]
  exact H'.tsum_le_tsum H HS

#print axioms alias_uniform_sum
end
end LLLCharge

namespace LLLCharge
noncomputable section

/-- Product Gaussian alias bound with a uniform constant on the entire
two-dimensional centered Weyl class cell. -/
theorem alias_finite_rect_uniform {c : ℝ} (hc : 0<c) :
    ∃ C : ℝ, 0≤C ∧ ∀ L x y : ℝ, 1≤L → |x|≤L/2 → |y|≤L/2 →
      ∀ (S T : Finset ℤ), (∑ j ∈ S, ∑ k ∈ T,
        Real.exp (-c*((x+(j : ℝ)*L)^2+(y+(k : ℝ)*L)^2))) ≤ C := by
  obtain ⟨C,hC⟩ := alias_uniform_sum hc
  refine ⟨(max C 0)^2,sq_nonneg _, ?_⟩
  intro L x y hL hx hy S T
  obtain ⟨sx,hx'⟩ := hC L x hL hx
  obtain ⟨sy,hy'⟩ := hC L y hL hy
  have gx : (∑ j ∈ S, gridTerm c L x j) ≤ max C 0 :=
    (sx.sum_le_tsum S (fun j _ => (Real.exp_pos _).le)).trans (hx'.trans (le_max_left _ _))
  have gy : (∑ j ∈ T, gridTerm c L y j) ≤ max C 0 :=
    (sy.sum_le_tsum T (fun j _ => (Real.exp_pos _).le)).trans (hy'.trans (le_max_left _ _))
  have E (j k : ℤ) : Real.exp (-c*((x+(j : ℝ)*L)^2+(y+(k : ℝ)*L)^2)) =
      gridTerm c L x j * gridTerm c L y k := by
    unfold gridTerm
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [E,← Finset.mul_sum]
  rw [← Finset.sum_mul, pow_two]
  exact mul_le_mul gx gy (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le) (le_max_right _ _)

#print axioms alias_finite_rect_uniform
end
end LLLCharge
