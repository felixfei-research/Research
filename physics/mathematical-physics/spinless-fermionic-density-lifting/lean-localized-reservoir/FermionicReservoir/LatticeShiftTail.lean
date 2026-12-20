import FermionicReservoir.LatticeSpatialNorm
import FermionicReservoir.RealCellKineticTail
import FermionicReservoir.PureMergeEnergy

/-!
# One-particle two-point tail energy for the actual signed pure lattice merge

The union of genuine grid corners at the two fixed first-particle positions
contains all active cell terms for *every* tail configuration. Thus the
pointwise finite signed merge bound integrates legitimately over the tail
without any summability condition or truncated lattice assumption.
-/

open Filter Set MeasureTheory
open scoped BigOperators
namespace FermionicReservoir

set_option maxHeartbeats 650000

variable {d : ℕ}

noncomputable def activeTwoPositionCorners
    (s : ℝ) (a : AxisCell d → ℝ) (z z' : AxisCell d) :
    Finset (ActiveReservoirIndex s a) := by
  classical
  exact (gridCorners s ((axisSplit d).symm z) ∪ gridCorners s ((axisSplit d).symm z')).subtype
    (fun k => 0 < latticeMass s a k)

private theorem fixedCellZero_outside_pair (s : ℝ) (a : AxisCell d → ℝ)
    (z z' : AxisCell d) (k : ActiveReservoirIndex s a)
    (hk : k ∉ activeTwoPositionCorners s a z z') :
    latticeCell s a k z = 0 ∧ latticeCell s a k z' = 0 := by
  classical
  have h := hk
  have kOutside : k.val ∉ gridCorners s ((axisSplit d).symm z) ∪
      gridCorners s ((axisSplit d).symm z') := by
    simpa only [activeTwoPositionCorners, Finset.mem_subtype] using h
  have hz : k.val ∉ gridCorners s ((axisSplit d).symm z) :=
    fun h' => kOutside (Finset.mem_union_left _ h')
  have hz' : k.val ∉ gridCorners s ((axisSplit d).symm z') :=
    fun h' => kOutside (Finset.mem_union_right _ h')
  unfold latticeCell latticeAmplitude
  simp only [gridWeight_eq_zero hz, gridWeight_eq_zero hz', zero_mul, zero_div, and_self]

private theorem real_integrable_squared_difference {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {u v : T → ℝ}
    (hM : Measurable u) (hN : Measurable v)
    (hu : Integrable (fun x => u x^2) μ) (hv : Integrable (fun x => v x^2) μ) :
    Integrable (fun x => (u x-v x)^2) μ := by
  apply ((hu.add hv).const_mul (2 : ℝ)).mono' ((hM.sub hN).pow_const 2).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    change ‖(u x-v x)^2‖ ≤ 2*(u x^2+v x^2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith only [sq_nonneg (u x+v x)]

private theorem measurable_axisCons {n : ℕ} (z : AxisCell d) :
    Measurable (fun y : Fin n → AxisCell d => (Fin.cons z y : Fin (n+1) → AxisCell d)) := by
  rw [measurable_pi_iff]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using (measurable_const : Measurable fun _ : Fin n → AxisCell d => z)
  · simpa only [Fin.cons_succ] using
      (measurable_pi_apply j : Measurable fun y : Fin n → AxisCell d => y j)

/-- Actual squared tail difference, with finite support from both physical
endpoints and predicted bound using only their actual CDF values/cell amplitudes. -/
theorem axisLatticeReservoir_first_tail_diff_le {n : ℕ} (δ : ℝ)
    (a : AxisCell d → ℝ) (haM : Measurable a) (ha : ∀ z, 0 ≤ a z)
    (hI : Integrable (fun z => a z^2) (AxisCellVolume d)) (z z' : AxisCell d) :
    let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
    (∫ y : Fin n → AxisCell d,
      (axisLatticeReservoir δ a (Fin.cons z' y) -
        axisLatticeReservoir δ a (Fin.cons z y))^2
      ∂(Measure.pi fun _ : Fin n => AxisCellVolume d)) ≤
      4 * ∑ k ∈ activeTwoPositionCorners s a z z',
      (latticeStateWeight n s a k)^2 *
        actualCellDifferenceConstant (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (n := n) (latticeCell s a k) z z' := by
  classical
  let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
  let S := activeTwoPositionCorners s a z z'
  let μ := Measure.pi fun _ : Fin n => AxisCellVolume d
  let c := latticeStateWeight n s a
  let b := latticeCell s a
  let G (k : ActiveReservoirIndex s a) (w : AxisCell d) (y : Fin n → AxisCell d) :=
    realCDFSlater (ν := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (b k) (Fin.cons w y)
  let H (k : ActiveReservoirIndex s a) (y : Fin n → AxisCell d) :=
    (c k * G k z' y-c k * G k z y)^2
  let Φ (w : AxisCell d) (y : Fin n → AxisCell d) := axisLatticeReservoir δ a (Fin.cons w y)
  have hPoint (y : Fin n → AxisCell d) :
      (Φ z' y-Φ z y)^2 ≤ 4 * ∑ k ∈ S, H k y := by
    change (mergeRealCDFSlaters (ν := (volume : Measure (EuclideanSpace ℝ (Fin d)))) b c (Fin.cons z' y) -
      mergeRealCDFSlaters (ν := (volume : Measure (EuclideanSpace ℝ (Fin d)))) b c (Fin.cons z y))^2 ≤ _
    exact mergeRealCDFSlaters_diff_sq_le S b c (Fin.cons z' y) (Fin.cons z y)
      (fun k hk => Or.inr ⟨0, by simpa [b] using (fixedCellZero_outside_pair s a z z' k hk).2⟩)
      (fun k hk => Or.inr ⟨0, by simpa [b] using (fixedCellZero_outside_pair s a z z' k hk).1⟩)
  have hGI (k : ActiveReservoirIndex s a) (w : AxisCell d) :
      Integrable (fun y => (G k w y)^2) μ :=
    realCDFSlater_sq_integrable_tail (b k) (latticeCell_measurable s a haM k)
      (latticeCell_sq_integrable s a haM hI k) w
  have hGM (k : ActiveReservoirIndex s a) (w : AxisCell d) :
      Measurable (G k w) :=
    (realCDFSlater_measurable (b k) (latticeCell_measurable s a haM k)
      (latticeCell_sq_integrable s a haM hI k)).comp (measurable_axisCons w)
  have hH (k : ActiveReservoirIndex s a) : Integrable (H k) μ := by
    have hI := real_integrable_squared_difference (hGM k z') (hGM k z) (hGI k z') (hGI k z)
    unfold H
    simp_rw [← mul_sub, mul_pow]
    exact hI.const_mul _
  have hΦM (w : AxisCell d) : Measurable (Φ w) :=
    (axisLatticeReservoir_measurable δ a haM hI).comp (measurable_axisCons w)
  have hΦI (w : AxisCell d) : Integrable (fun y => (Φ w y)^2) μ :=
    axisLatticeReservoir_tail_sq_integrable δ a haM ha hI w
  have hΦDiff : Integrable (fun y => (Φ z' y-Φ z y)^2) μ :=
    real_integrable_squared_difference (hΦM z') (hΦM z) (hΦI z') (hΦI z)
  have hHsum : Integrable (fun y => ∑ k ∈ S, H k y) μ :=
    integrable_finset_sum _ (fun k _ => hH k)
  have hEach (k : ActiveReservoirIndex s a) :
      (∫ y, H k y ∂μ) ≤ (c k)^2 *
        actualCellDifferenceConstant (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (n := n) (b k) z z' := by
    unfold H
    simp_rw [← mul_sub, mul_pow, integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (actualCellDifference_sq_integral_bound (b k) (latticeCell_measurable s a haM k)
        (latticeCell_sq_integrable s a haM hI k) (latticeCell_normalized s a k) z z')
      (sq_nonneg _)
  change (∫ y, (Φ z' y-Φ z y)^2 ∂μ) ≤ _
  calc
    _ ≤ ∫ y, 4 * ∑ k ∈ S, H k y ∂μ := integral_mono hΦDiff (hHsum.const_mul _) hPoint
    _ = 4 * ∑ k ∈ S, ∫ y, H k y ∂μ := by
      rw [integral_const_mul, integral_finset_sum _ (fun k _ => hH k)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => hEach k)) (by norm_num)

end FermionicReservoir
