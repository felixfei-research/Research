import LLLPhysicalClassWeight
namespace LLLCharge
noncomputable section

theorem physicalRadius_lower {a : ℝ} (ha : 0<a) (q : ℤ × ℤ) (hq : q ≠ 0) :
    a ≤ physicalRadius a q := by
  have hq' : q.1 ≠ 0 ∨ q.2 ≠ 0 := by
    by_contra! h
    exact hq (Prod.ext h.1 h.2)
  have H (m : ℤ) (hm : m≠0) : 1 ≤ (m:ℝ)^2 := by
    have h : (1:ℤ) ≤ m*m := by
      by_cases hp : 0<m
      · exact le_trans (by omega : (1:ℤ) ≤ m) (by nlinarith)
      · nlinarith [show m≤ -1 by omega]
    exact_mod_cast (show (1:ℤ) ≤ m^2 by simpa [pow_two] using h)
  apply (Real.le_sqrt ha.le (by positivity)).2
  obtain h|h := hq'
  · nlinarith [mul_le_mul_of_nonneg_right (H q.1 h) (sq_nonneg a),sq_nonneg ((q.2:ℝ)*a)]
  · nlinarith [mul_le_mul_of_nonneg_right (H q.2 h) (sq_nonneg a),sq_nonneg ((q.1:ℝ)*a)]

set_option maxHeartbeats 1000000 in
theorem coulomb_lattice_summability {a : ℝ} (ha : 0<a) :
    Summable (fun q : ℤ × ℤ => coulombWeight (physicalRadius a q)) := by
  let c := a^2/2
  have hc : 0<c := by dsimp [c]; positivity
  obtain ⟨_,H⟩ := alias_uniform_sum hc
  have hg := (H 1 0 le_rfl (by norm_num)).1
  let g := fun p : ℤ × ℤ => (2*Real.pi/a) * gridTerm c 1 0 p.1 * gridTerm c 1 0 p.2
  have HN : 0 ≤ 2*Real.pi/a := by positivity
  have HS : Summable g := by
    refine (summable_prod_of_nonneg (fun p => ?_)).2 ⟨?_,?_⟩
    · exact mul_nonneg (mul_nonneg HN (Real.exp_pos _).le) (Real.exp_pos _).le
    · intro j
      change Summable (fun k => ((2*Real.pi/a)*gridTerm c 1 0 j)*gridTerm c 1 0 k)
      exact hg.mul_left _
    · change Summable (fun j => ∑' k, ((2*Real.pi/a)*gridTerm c 1 0 j)*gridTerm c 1 0 k)
      simp_rw [tsum_mul_left]
      exact (hg.mul_left _).mul_right _
  refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) HS
  · unfold coulombWeight physicalRadius; positivity
  · by_cases hq : q = 0
    · subst q
      norm_num [coulombWeight,physicalRadius,g,gridTerm,HN]
    · have Hq := physicalRadius_lower ha q hq
      have hpos : 0 < physicalRadius a q := ha.trans_le Hq
      have he : Real.exp (-(physicalRadius a q)^2/2) =
          gridTerm c 1 0 q.1 * gridTerm c 1 0 q.2 := by
        unfold gridTerm
        rw [← Real.exp_add]
        unfold physicalRadius c
        rw [Real.sq_sqrt (by positivity)]
        congr 1
        ring
      unfold coulombWeight g
      rw [he, mul_assoc]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) ha Hq)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

#print axioms coulomb_lattice_summability
end
end LLLCharge
