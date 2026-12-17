import GroupedAtoms
import Mathlib.Tactic.FieldSimp

namespace ChenDokovic
open scoped BigOperators Matrix

noncomputable def qubitA (t : ℂ) : ℂ :=
  ((Real.sqrt (1+Complex.normSq t))⁻¹ : ℝ)

noncomputable def qubitB (t : ℂ) : ℂ := qubitA t * t

private theorem sqrtNormSq_pos (t : ℂ) : 0 < Real.sqrt (1+Complex.normSq t) :=
  Real.sqrt_pos.mpr (by linarith [Complex.normSq_nonneg t])

theorem unit_from_chart (t : ℂ) :
    Complex.normSq (qubitA t) + Complex.normSq (qubitB t) = 1 := by
  unfold qubitB qubitA
  rw [Complex.normSq_mul,Complex.normSq_ofReal,← pow_two,inv_pow,Real.sq_sqrt]
  · have h : 1+Complex.normSq t ≠ 0 := by linarith [Complex.normSq_nonneg t]
    field_simp
  · linarith [Complex.normSq_nonneg t]

theorem symPower_chart (n : ℕ) (t : ℂ) (j : Fin (n+1)) :
    symPower n (qubitA t) (qubitB t) j =
      ((Real.sqrt (n.choose j.val) : ℝ) : ℂ) * (qubitA t)^n * t^j.val := by
  unfold symPower qubitB
  rw [mul_pow]
  calc
    _ = ((Real.sqrt (n.choose j.val) : ℝ) : ℂ) *
         ((qubitA t)^(n-j.val) * (qubitA t)^j.val) * t ^ j.val := by ring
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)]

theorem phase_rankOne {ι : Type*} (v : ι → ℂ) (c : ℂ)
    (hc : Complex.normSq c = 1) : rankOne (fun j => c*v j) = rankOne v := by
  ext i j
  unfold rankOne
  simp only [map_mul]
  have h : c*(starRingEnd ℂ) c = 1 := by rw [Complex.mul_conj,hc,Complex.ofReal_one]
  calc
    _ = (c*(starRingEnd ℂ) c)*(v i*(starRingEnd ℂ) (v j)) := by ring
    _ = _ := by rw [h,one_mul]

theorem unit_scale_of_unit {ι : Type*} [Fintype ι] (v : ι → ℂ) (c : ℂ)
    (hv : UnitVector v) (hcv : UnitVector (fun j => c*v j)) : Complex.normSq c = 1 := by
  unfold UnitVector at hv hcv
  simp only [Complex.normSq_mul,← Finset.mul_sum,hv,mul_one] at hcv
  exact hcv

/-- The geometric branch in the Hankel theorem is a fourth power of a
single normalized qubit, exactly as a rank-one projector. -/
theorem geometric_rankOne_is_fourth (v : Fin 5 → ℂ) (c t : ℂ)
    (hu : UnitVector v)
    (hg : ∀ j, v j = ((Real.sqrt ((4).choose j.val) : ℝ) : ℂ) * c * t^j.val) :
    rankOne v = rankOne (symPower 4 (qubitA t) (qubitB t)) := by
  have ha : qubitA t ≠ 0 := by
    unfold qubitA
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (sqrtNormSq_pos t).ne')
  let z := c / (qubitA t)^4
  have hv : v = fun j => z * symPower 4 (qubitA t) (qubitB t) j := by
    funext j
    rw [hg j,symPower_chart]
    have hz : z * (qubitA t)^4 = c := div_mul_cancel₀ _ (pow_ne_zero _ ha)
    calc
      _ = ((Real.sqrt ((4).choose j.val) : ℝ) : ℂ) *
          (z * (qubitA t)^4) * t^j.val := by rw [hz]
      _ = _ := by ring
  have hn := symPower_unit 4 (qubitA t) (qubitB t) (unit_from_chart t)
  have hzz : Complex.normSq z = 1 :=
    unit_scale_of_unit _ z hn (hv ▸ hu)
  rw [hv,phase_rankOne _ _ hzz]

#print axioms unit_from_chart
#print axioms geometric_rankOne_is_fourth
end ChenDokovic
