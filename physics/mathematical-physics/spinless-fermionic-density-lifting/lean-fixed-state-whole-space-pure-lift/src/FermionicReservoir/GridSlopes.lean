import FermionicReservoir.GridPartition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Field

/-!
# Quantitative derivatives of the constructed reservoir weights

For each tensor weight, this constructs the true coordinate derivative at
every point away from its two one-dimensional endpoints. The sum of its
squared coordinate derivatives over all lattice cells is at most
(π/(2s))². The distributional integration-by-parts extension at the
endpoints and the product with the input H¹ amplitude are separate.
-/

open scoped BigOperators Topology
open Set Filter

namespace FermionicReservoir

/- The two-line cosine derivative calculation follows the formula in
Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv, Apache-2.0:
Copyright (c) 2018 Chris Hughes. Authors: Chris Hughes, Abhimanyu Pallavi
Sudhir, Jean Lo, Calle Sønne, Benjamin Davidson. Avoids that file's
additional uncompiled Mathlib dependencies, not a new derivative theorem. -/
private theorem reservoirCos_hasDerivAt (x : ℝ) :
    HasDerivAt Real.cos (-Real.sin x) x := by
  have h (z : ℂ) : HasStrictDerivAt Complex.cos (-Complex.sin z) z := by
    simp only [Complex.sin, div_eq_mul_inv, neg_mul_eq_neg_mul]
    convert (((hasStrictDerivAt_id z).mul_const Complex.I).cexp.add
      ((hasStrictDerivAt_id z).fun_neg.mul_const Complex.I).cexp).mul_const (2 : ℂ)⁻¹ using 1
    simp only [id]
    ring
  exact (h x).hasDerivAt.real_of_complex

noncomputable def cosineWindowSlope (t : ℝ) : ℝ :=
  if |t| < 1 then -(Real.pi / 2) * Real.sin (Real.pi / 2 * t) else 0

private theorem cosineWindow_of_abs_lt {t : ℝ} (h : |t| < 1) :
    cosineWindow t = Real.cos (Real.pi / 2 * t) := by
  rw [cosineWindow, min_eq_right h.le]
  have hp : 0 ≤ Real.pi / 2 := by positivity
  calc
    _ = Real.cos |Real.pi / 2 * t| := by rw [abs_mul, abs_of_nonneg hp]
    _ = _ := Real.cos_abs (Real.pi / 2 * t)

theorem cosineWindow_hasDerivAt {t : ℝ} (ht : |t| ≠ 1) :
    HasDerivAt cosineWindow (cosineWindowSlope t) t := by
  rcases lt_or_gt_of_ne ht with hi | he
  · rw [cosineWindowSlope, if_pos hi]
    have h := (reservoirCos_hasDerivAt (Real.pi / 2 * t)).comp t
      ((hasDerivAt_id t).const_mul (Real.pi / 2))
    have hh : HasDerivAt (fun y : ℝ => Real.cos (Real.pi / 2 * y))
        (-(Real.pi / 2) * Real.sin (Real.pi / 2 * t)) t := by
      convert h using 1 <;> simp [Function.comp_def] <;> ring
    refine hh.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ y : ℝ in 𝓝 t, |y| < 1 :=
      (continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hi))
    filter_upwards [hev] with y hy
    exact cosineWindow_of_abs_lt hy
  · rw [cosineWindowSlope, if_neg (not_lt_of_gt he)]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ y : ℝ in 𝓝 t, 1 < |y| :=
      (continuous_abs.continuousAt.preimage_mem_nhds (Ioi_mem_nhds he))
    filter_upwards [hev] with y hy
    exact cosineWindow_eq_zero hy.le

theorem cosineWindowSlope_grid_zero {t : ℝ} {k : ℤ} (hk : k ∉ adjacentGrid t) :
    cosineWindowSlope (t - (k : ℝ)) = 0 := by
  unfold cosineWindowSlope
  exact if_neg (fun h => hk (grid_neighbor_of_abs_lt h))

theorem cosineWindowSlope_square_sum (t : ℝ) :
    ∑ k ∈ adjacentGrid t, (cosineWindowSlope (t - (k : ℝ)))^2 ≤ (Real.pi / 2)^2 := by
  let n : ℤ := ⌊t⌋
  let u : ℝ := t - (n : ℝ)
  let a : ℝ := Real.pi / 2
  have h₀ : (n : ℝ) ≤ t := Int.floor_le t
  have h₁ : t < (n : ℝ) + 1 := Int.lt_floor_add_one t
  have hu₀ : 0 ≤ u := sub_nonneg.mpr h₀
  have hu₁ : u < 1 := by dsimp [u]; linarith
  have ht : t - ((n + 1 : ℤ) : ℝ) = u - 1 := by push_cast; dsimp [u]; ring
  have hl : cosineWindowSlope u = -a * Real.sin (a * u) := by
    rw [cosineWindowSlope, abs_of_nonneg hu₀, if_pos hu₁]
  have hp : n ∉ ({n+1} : Finset ℤ) := by simp only [Finset.mem_singleton]; omega
  change (∑ k ∈ insert n {n+1}, (cosineWindowSlope (t - (k : ℝ)))^2) ≤ a^2
  rw [Finset.sum_insert hp, Finset.sum_singleton, ht]
  change (cosineWindowSlope u)^2 + (cosineWindowSlope (u - 1))^2 ≤ a^2
  rcases hu₀.eq_or_lt with he | hpos
  · rw [← he]
    have hzero : cosineWindowSlope 0 = 0 := by norm_num [cosineWindowSlope]
    have hneg : cosineWindowSlope (0 - 1) = 0 := by norm_num [cosineWindowSlope]
    rw [hzero, hneg, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
    exact sq_nonneg _
  · have habs : |u - 1| < 1 := by
      rw [abs_of_nonpos (by linarith [hu₁])]
      linarith
    have hr : cosineWindowSlope (u - 1) = a * Real.cos (a * u) := by
      rw [cosineWindowSlope, if_pos habs]
      change -a * Real.sin (a * (u - 1)) = _
      rw [show a * (u - 1) = a * u - Real.pi / 2 by dsimp [a]; ring,
        Real.sin_sub_pi_div_two]
      ring
    rw [hl, hr]
    calc
      _ = a^2 * (Real.sin (a*u)^2 + Real.cos (a*u)^2) := by ring
      _ ≤ _ := by simp [Real.sin_sq_add_cos_sq]

section Tensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def gridFactorSlope (s : ℝ) (k : ι → ℤ) (x : EuclideanSpace ℝ ι)
    (i j : ι) : ℝ :=
  if j = i then cosineWindowSlope (x j / s - (k j : ℝ))
  else cosineWindow (x j / s - (k j : ℝ))

noncomputable def gridPartial (s : ℝ) (k : ι → ℤ) (x : EuclideanSpace ℝ ι) (i : ι) : ℝ :=
  (∏ j, gridFactorSlope s k x i j) / s

theorem gridPartial_hasDerivAt (s : ℝ) (k : ι → ℤ) (x : EuclideanSpace ℝ ι) (i : ι)
    (hi : |x i / s - (k i : ℝ)| ≠ 1) :
    HasDerivAt (fun t : ℝ => gridWeight s k
      (x + EuclideanSpace.single i t)) (gridPartial s k x i) 0 := by
  let f : ℝ → ℝ := fun t => cosineWindow ((x i + t)/s - (k i : ℝ))
  let cp : ℝ := ∏ j ∈ Finset.univ.erase i, cosineWindow (x j / s - (k j : ℝ))
  have haf : HasDerivAt (fun t : ℝ => (x i + t)/s - (k i : ℝ)) (1 / s) 0 := by
    exact (((hasDerivAt_id 0).const_add (x i)).div_const s).sub_const _
  have hf : HasDerivAt f (cosineWindowSlope (x i/s - (k i : ℝ)) * (1/s)) 0 := by
    have hw : HasDerivAt cosineWindow (cosineWindowSlope (x i/s - (k i : ℝ)))
        ((x i + 0) / s - (k i : ℝ)) := by
      simpa only [add_zero] using cosineWindow_hasDerivAt hi
    simpa [f, Function.comp_def] using hw.comp 0 haf
  have hg : (fun t : ℝ => gridWeight s k
      (x + EuclideanSpace.single i t)) = fun t => f t * cp := by
    funext t
    unfold gridWeight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [PiLp.add_apply, EuclideanSpace.single_apply, if_pos rfl, f]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := (Finset.mem_erase.mp hj).1
    simp [hj']
  rw [hg]
  have hp : gridPartial s k x i =
      (cosineWindowSlope (x i/s - (k i : ℝ)) * (1/s)) * cp := by
    unfold gridPartial
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hcp : (∏ j ∈ Finset.univ.erase i, gridFactorSlope s k x i j) = cp := by
      dsimp [cp]
      apply Finset.prod_congr rfl
      intro j hj
      simp [gridFactorSlope, (Finset.mem_erase.mp hj).1]
    rw [hcp]
    simp [gridFactorSlope, div_eq_mul_inv] <;> ring
  rw [hp]
  exact hf.mul_const cp

theorem gridPartial_eq_zero {s : ℝ} {x : EuclideanSpace ℝ ι} {k : ι → ℤ}
    (hk : k ∉ gridCorners s x) (i : ι) : gridPartial s k x i = 0 := by
  have h : ¬ (∀ j, k j ∈ adjacentGrid (x j / s)) := by
    simpa only [gridCorners, Fintype.mem_piFinset] using hk
  push_neg at h
  obtain ⟨j, hj⟩ := h
  have hz : gridFactorSlope s k x i j = 0 := by
    unfold gridFactorSlope
    split_ifs
    · exact cosineWindowSlope_grid_zero hj
    · exact cosineWindow_grid_zero hj
  unfold gridPartial
  rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, zero_div]

/-- Uniform whole-lattice kinetic multiplier bound in each coordinate. -/
theorem gridPartial_square_sum (s : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    ∑' k : ι → ℤ, (gridPartial s k x i)^2 ≤ (Real.pi / 2)^2 / s^2 := by
  rw [tsum_eq_sum (s := gridCorners s x)]
  · conv_lhs =>
      simp only [gridPartial, div_pow, ← Finset.prod_pow]
      rw [← Finset.sum_div]
    let a : ι → ℤ → ℝ := fun j l =>
      (if j = i then cosineWindowSlope (x j / s - (l : ℝ))
        else cosineWindow (x j / s - (l : ℝ)))^2
    change ((∑ k ∈ Fintype.piFinset (fun j : ι => adjacentGrid (x j / s)),
      ∏ j, a j (k j)) / s^2) ≤ _
    rw [← Finset.prod_univ_sum (fun j : ι => adjacentGrid (x j / s)) a]
    have hh (j : ι) (hj : j ≠ i) :
        ∑ l ∈ adjacentGrid (x j / s),
          (if j = i then cosineWindowSlope (x j / s - (l : ℝ))
          else cosineWindow (x j / s - (l : ℝ)))^2 = 1 := by
      simpa only [if_neg hj] using cosineWindow_square_partition (x j / s)
    change (∏ j, ∑ l ∈ adjacentGrid (x j / s),
        (if j = i then cosineWindowSlope (x j / s - (l : ℝ))
        else cosineWindow (x j / s - (l : ℝ)))^2) / s^2 ≤ _
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => hh j hj)]
    simp only [if_pos rfl]
    exact div_le_div_of_nonneg_right (cosineWindowSlope_square_sum (x i / s)) (sq_nonneg s)
  · intro k hk
    rw [gridPartial_eq_zero hk i, zero_pow (by decide : (2 : ℕ) ≠ 0)]

end Tensor

end FermionicReservoir
