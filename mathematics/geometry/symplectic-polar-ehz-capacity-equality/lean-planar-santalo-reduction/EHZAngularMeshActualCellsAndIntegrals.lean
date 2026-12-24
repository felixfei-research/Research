import EHZActualUniformTangentPolygonExactArea
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators Topology
namespace EHZQuarterTurn

/-- Right-closed cells: the mesh index is unambiguous also at grid points. -/
def ehzAngularCellIndex (m : ℕ) (x : ℝ) : ℤ := ⌈x / ehzAngularStep m⌉ - 1
def ehzAngularCellLeft (m : ℕ) (x : ℝ) : ℝ := ehzAngularNode m (ehzAngularCellIndex m x)
def ehzAngularCellRight (m : ℕ) (x : ℝ) : ℝ := ehzAngularNode m (ehzAngularCellIndex m x + 1)

theorem ehzAngularCell_bounds (m : ℕ) (hm : 0 < m) (x : ℝ) :
    ehzAngularCellLeft m x < x ∧ x ≤ ehzAngularCellRight m x ∧
      ehzAngularCellRight m x - ehzAngularCellLeft m x = ehzAngularStep m := by
  let d := ehzAngularStep m
  have hd : 0 < d := ehzAngularStep_pos hm
  let j : ℤ := ⌈x / d⌉
  have hj := (Int.ceil_eq_iff (a := x / d) (z := j)).mp rfl
  have he₁ : ehzAngularCellLeft m x = ((j : ℝ) - 1) * d := by
    simp only [ehzAngularCellLeft, ehzAngularCellIndex, ehzAngularNode, j, d,
      Int.cast_sub, Int.cast_one]
  have he₂ : ehzAngularCellRight m x = (j : ℝ) * d := by
    simp only [ehzAngularCellRight, ehzAngularCellIndex, ehzAngularNode, j, d,
      sub_add_cancel]
  rw [he₁, he₂]
  exact ⟨(lt_div_iff₀ hd).mp hj.1, (div_le_iff₀ hd).mp hj.2, by ring⟩

theorem ehzAngularCellIndex_on_cell {m : ℕ} (hm : 0 < m) (j : ℤ) (x : ℝ)
    (hx : x ∈ Ioc (ehzAngularNode m j) (ehzAngularNode m (j + 1))) :
    ehzAngularCellIndex m x = j := by
  let d := ehzAngularStep m
  have hd : 0 < d := ehzAngularStep_pos hm
  have h₁ : (j : ℝ) * d < x := hx.1
  have h₂ : x ≤ ((j : ℝ) + 1) * d := by
    simpa only [ehzAngularNode, d, Int.cast_add, Int.cast_one] using hx.2
  have hceil : ⌈x / d⌉ = j + 1 := by
    refine Int.ceil_eq_iff.mpr ⟨?_, ?_⟩
    · simpa only [Int.cast_add, Int.cast_one, add_sub_cancel_right] using (lt_div_iff₀ hd).mpr h₁
    · simpa only [Int.cast_add, Int.cast_one] using (div_le_iff₀ hd).mpr h₂
  change ⌈x / d⌉ - 1 = j
  rw [hceil, add_sub_cancel_right]

theorem measurable_ehzAngularCellIndex (m : ℕ) : Measurable (ehzAngularCellIndex m) :=
  (Int.measurable_ceil.comp (measurable_id.div_const _)).sub_const _

theorem measurable_ehzAngularCellLeft (m : ℕ) : Measurable (ehzAngularCellLeft m) :=
  (measurable_of_countable (ehzAngularNode m)).comp (measurable_ehzAngularCellIndex m)

theorem measurable_ehzAngularCellRight (m : ℕ) : Measurable (ehzAngularCellRight m) :=
  (measurable_of_countable (fun j : ℤ => ehzAngularNode m (j + 1))).comp
    (measurable_ehzAngularCellIndex m)

theorem ehzAngularStep_tendsto_zero :
    Tendsto (fun m : ℕ => ehzAngularStep (m + 1)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (Real.pi / 2)
  have he (m : ℕ) : Real.pi / 2 * (1 / ((m : ℝ) + 1)) = ehzAngularStep (m + 1) := by
    have hn : (m : ℝ) + 1 ≠ 0 := by positivity
    simp only [ehzAngularStep, Nat.cast_add, Nat.cast_one]
    field_simp [hn] <;> ring
  simpa only [he, mul_zero] using h

theorem ehzAngularCell_edges_tendsto (x : ℝ) :
    Tendsto (fun m : ℕ => ehzAngularCellLeft (m + 1) x) atTop (𝓝 x) ∧
      Tendsto (fun m : ℕ => ehzAngularCellRight (m + 1) x) atTop (𝓝 x) := by
  have hb (m : ℕ) := ehzAngularCell_bounds (m + 1) (Nat.succ_pos m) x
  have hL (m : ℕ) : dist (ehzAngularCellLeft (m + 1) x) x ≤ ehzAngularStep (m + 1) := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hb m).1)]
    linarith only [(hb m).2.1, (hb m).2.2]
  have hU (m : ℕ) : dist (ehzAngularCellRight (m + 1) x) x ≤ ehzAngularStep (m + 1) := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hb m).2.1)]
    linarith only [(hb m).1, (hb m).2.2]
  constructor
  · refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    exact (ehzAngularStep_tendsto_zero.eventually (Iio_mem_nhds hε)).mono
      (fun m hm => (hL m).trans_lt hm)
  · refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    exact (ehzAngularStep_tendsto_zero.eventually (Iio_mem_nhds hε)).mono
      (fun m hm => (hU m).trans_lt hm)

/-- Literally integrate a cell-constant function on the exact full mesh.
No limiting passage in this identity. -/
theorem ehzAngularMesh_step_integral (m : ℕ) (hm : 0 < m) (v : ℤ → ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), v (ehzAngularCellIndex m x)) =
      ehzAngularStep m * ∑ j ∈ Finset.range (4 * m), v (j : ℤ) := by
  let a : ℕ → ℝ := fun j => ehzAngularNode m (j : ℤ)
  let V : ℝ → ℝ := fun x => v (ehzAngularCellIndex m x)
  let d := ehzAngularStep m
  have hd : 0 < d := ehzAngularStep_pos hm
  have hstep (j : ℕ) : a (j + 1) - a j = d := by
    unfold a ehzAngularNode d
    push_cast
    ring
  have hle (j : ℕ) : a j ≤ a (j + 1) := by linarith only [hstep j, hd]
  have hci (j : ℕ) :
      Set.EqOn V (fun _ => v (j : ℤ)) (uIoc (a j) (a (j + 1))) := by
    rw [uIoc_of_le (hle j)]
    intro t ht
    have ht' : t ∈ Ioc (ehzAngularNode m (j : ℤ))
        (ehzAngularNode m ((j : ℤ) + 1)) := by
      simpa only [a, Nat.cast_add, Nat.cast_one] using ht
    exact congrArg v (ehzAngularCellIndex_on_cell hm (j : ℤ) t ht')
  have hi (j : ℕ) : IntervalIntegrable V volume (a j) (a (j + 1)) :=
    (intervalIntegrable_congr (hci j)).mpr intervalIntegrable_const
  have hI (j : ℕ) : (∫ x in a j..a (j + 1), V x) = d * v (j : ℤ) := by
    have h : (∫ x in a j..a (j + 1), V x) = ∫ _ in a j..a (j + 1), v (j : ℤ) :=
      intervalIntegral.integral_congr_ae_restrict
        (ae_restrict_of_forall_mem measurableSet_uIoc (hci j))
    rw [h, intervalIntegral.integral_const, smul_eq_mul, hstep]
  have h0 : a 0 = 0 := by simp [a, ehzAngularNode]
  have hT : a (4 * m) = 2 * Real.pi := by
    simpa only [a, Nat.cast_mul, Nat.cast_ofNat] using ehzAngularNode_four_m m hm
  have hcalc : (∑ j ∈ Finset.range (4 * m), ∫ x in a j..a (j + 1), V x) =
      ∫ x in a 0..a (4 * m), V x :=
    intervalIntegral.sum_integral_adjacent_intervals (fun j _ => hi j)
  rw [h0, hT] at hcalc
  change (∫ x in (0 : ℝ)..(2 * Real.pi), V x) = _
  rw [← hcalc]
  simp only [hI, ← Finset.mul_sum]
  rfl

#print axioms ehzAngularMesh_step_integral
#print axioms ehzAngularCell_edges_tendsto

end EHZQuarterTurn
