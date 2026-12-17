import Mathlib.Tactic.IntervalCases
import GroupedAtoms
import HankelGeometry
import ProjectiveQubit
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace ChenDokovic
open scoped BigOperators Matrix

noncomputable def weightBinomial (n : ℕ) (i : Fin (n+1)) : ℂ :=
  (Real.sqrt (n.choose i.val) : ℝ)

theorem weightBinomial_ne_zero (n : ℕ) (i : Fin (n+1)) :
    weightBinomial n i ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  apply ne_of_gt
  apply Real.sqrt_pos.mpr
  exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ i.isLt)

theorem productVector_unit {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℂ) (v : κ → ℂ) (hu : UnitVector u) (hv : UnitVector v) :
    UnitVector (productVector u v) := by
  unfold UnitVector at *
  rw [Fintype.sum_prod_type]
  simp only [productVector,Complex.normSq_mul,← Finset.mul_sum,hv,mul_one,hu]

theorem grouped_chart_vector (r : ℕ) (hr : r≤4) (t : ℂ)
    (i : Fin (r+1)) (j : Fin ((4-r)+1)) :
    productVector (symPower r (qubitA t) (qubitB t))
      (symPower (4-r) (qubitA t) (qubitB t)) (i,j) =
      weightBinomial r i*weightBinomial (4-r) j*(qubitA t)^4*t^(i.val+j.val) := by
  unfold productVector
  rw [symPower_chart,symPower_chart]
  unfold weightBinomial
  calc
    _ = (↑(Real.sqrt (r.choose i.val)) : ℂ) *
      (↑(Real.sqrt ((4-r).choose j.val)) : ℂ) *
      ((qubitA t)^r*(qubitA t)^(4-r))*(t^i.val * t^j.val) := by ring
    _ = _ := by rw [← pow_add,← pow_add,Nat.add_sub_of_le hr]

theorem symPower_pole (n : ℕ) (j : Fin (n+1)) :
    symPower n 0 1 j = if j.val=n then 1 else 0 := by
  unfold symPower
  split
  · rename_i hj
    simp [hj]
  · rename_i hj
    have hh : n-j.val ≠ 0 := by have := j.isLt; omega
    simp [zero_pow hh]

/-- Every normalized product on a symmetric fourth-power anti-diagonal
coefficient array (in either grouping) is the projector of an identical
qubit tensor, including the south pole. -/
theorem symmetric_grouped_product_is_power
    (r : ℕ) (hr : r=1 ∨ r=2)
    (u : Fin (r+1) → ℂ) (v : Fin ((4-r)+1) → ℂ)
    (hu : UnitVector u) (hv : UnitVector v)
    (c : ℕ → ℂ)
    (hc : ∀ (i : Fin (r+1)) (j : Fin ((4-r)+1)),
      u i*v j = weightBinomial r i*weightBinomial (4-r) j * c (i.val+j.val)) :
    ∃ a b : ℂ, Complex.normSq a + Complex.normSq b = 1 ∧
      rankOne (productVector u v) = groupedPowerProjector r a b := by
  have h4 : r≤4 := by omega
  let U := fun i : ℕ => if hi : i≤r then
    u ⟨i,Nat.lt_succ_of_le hi⟩ / weightBinomial r ⟨i,Nat.lt_succ_of_le hi⟩ else 0
  let V := fun j : ℕ => if hj : j≤4-r then
    v ⟨j,Nat.lt_succ_of_le hj⟩ / weightBinomial (4-r) ⟨j,Nat.lt_succ_of_le hj⟩ else 0
  have hfac : ∀ i j : ℕ, i≤r → j≤4-r → c (i+j)=U i*V j := by
    intro i j hi hj
    rw [show U i = _ from dif_pos hi,show V j = _ from dif_pos hj,
      div_mul_div_comm,hc ⟨i,Nat.lt_succ_of_le hi⟩ ⟨j,Nat.lt_succ_of_le hj⟩]
    symm
    exact mul_div_cancel_left₀ _
      (mul_ne_zero (weightBinomial_ne_zero _ _) (weightBinomial_ne_zero _ _))
  have hgeo :
      (∃ t : ℂ, c 1=c 0*t ∧ c 2=c 0*t^2 ∧ c 3=c 0*t^3 ∧ c 4=c 0*t^4) ∨
      (c 0=0 ∧ c 1=0 ∧ c 2=0 ∧ c 3=0) := by
    rcases hr with hr|hr
    · apply grouped14_geometric_or_pole c U V
      intro i j hi hj
      exact hfac i j (by omega) (by omega)
    · apply grouped22_geometric_or_pole c U V
      intro i j hi hj
      exact hfac i j (by omega) (by omega)
  have hunit := productVector_unit u v hu hv
  rcases hgeo with ⟨t,h1,h2,h3,h5⟩|⟨h0,h1,h2,h3⟩
  · refine ⟨qubitA t,qubitB t,unit_from_chart t,?_⟩
    have ha : qubitA t ≠ 0 := by
      unfold qubitA
      exact Complex.ofReal_ne_zero.mpr
        (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by linarith [Complex.normSq_nonneg t])))
    let z := c 0/(qubitA t)^4
    have hz : z*(qubitA t)^4=c 0 := div_mul_cancel₀ _ (pow_ne_zero _ ha)
    let g := productVector (symPower r (qubitA t) (qubitB t))
      (symPower (4-r) (qubitA t) (qubitB t))
    have he : productVector u v = fun p => z*g p := by
      funext p
      rcases p with ⟨i,j⟩
      have hbnd : i.val+j.val≤4 := by have := i.isLt; have := j.isLt; omega
      have hcoef : c (i.val+j.val) = c 0 * t^(i.val+j.val) := by
        generalize i.val+j.val = n at hbnd ⊢
        interval_cases n <;> simp [h1,h2,h3,h5]
      change u i*v j = z*productVector _ _ (i,j)
      rw [hc i j,hcoef,grouped_chart_vector r h4]
      calc
        _ = weightBinomial r i * weightBinomial (4-r) j *
            ((z*(qubitA t)^4)*t^(i.val+j.val)) := by rw [hz]
        _ = _ := by ring
    have hgunit : UnitVector g := productVector_unit _ _
      (symPower_unit r _ _ (unit_from_chart t))
      (symPower_unit (4-r) _ _ (unit_from_chart t))
    unfold groupedPowerProjector
    rw [he,phase_rankOne _ _ (unit_scale_of_unit g z hgunit (he ▸ hunit))]
  · refine ⟨0,1,by simp,?_⟩
    let g := productVector (symPower r 0 1) (symPower (4-r) 0 1)
    have he : productVector u v = fun p => c 4*g p := by
      funext p
      rcases p with ⟨i,j⟩
      have hi := Nat.le_of_lt_succ i.isLt
      have hj := Nat.le_of_lt_succ j.isLt
      change u i*v j = c 4*productVector (symPower r 0 1) (symPower (4-r) 0 1) (i,j)
      rw [hc i j,productVector,symPower_pole r,symPower_pole (4-r)]
      by_cases h : i.val+j.val=4
      · have hi' : i.val=r := by omega
        have hj' : j.val=4-r := by omega
        simp [hi',hj',weightBinomial,Nat.add_sub_of_le h4]
      · have hk : c (i.val+j.val)=0 := by
          have hl : i.val+j.val≤3 := by omega
          generalize i.val+j.val = n at hl ⊢
          interval_cases n <;> assumption
        rw [hk]
        by_cases h' : i.val=r
        · have h'' : j.val≠4-r := by omega
          simp [h',h'']
        · simp [h']
    have hgunit : UnitVector g := productVector_unit _ _
      (symPower_unit r 0 1 (by simp)) (symPower_unit (4-r) 0 1 (by simp))
    unfold groupedPowerProjector
    rw [he,phase_rankOne _ _ (unit_scale_of_unit g (c 4) hgunit (he ▸ hunit))]

#print axioms productVector_unit
#print axioms symmetric_grouped_product_is_power
end ChenDokovic
