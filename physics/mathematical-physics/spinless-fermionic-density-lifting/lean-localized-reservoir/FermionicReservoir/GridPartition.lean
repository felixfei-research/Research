import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic

/-!
# Actual square partition and geometry of the localized reservoir

Every weight below is constructed. There is no caller-supplied lattice
partition or compact-support assumption. The collision quantity is the
sum over i < j and the cutoff is the literal δ/2. This module does not
identify distributional derivatives or construct the fermionic state.
-/

open scoped BigOperators
open Set

namespace FermionicReservoir

noncomputable def cosineWindow (t : ℝ) : ℝ :=
  Real.cos (Real.pi / 2 * min 1 |t|)

theorem cosineWindow_nonneg (t : ℝ) : 0 ≤ cosineWindow t := by
  have h₀ : 0 ≤ min (1 : ℝ) |t| := le_min zero_le_one (abs_nonneg t)
  have h₁ : min (1 : ℝ) |t| ≤ 1 := min_le_left _ _
  have hp : 0 ≤ Real.pi / 2 := by positivity
  unfold cosineWindow
  apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
  · have := mul_nonneg hp h₀
    linarith
  · simpa using mul_le_mul_of_nonneg_left h₁ hp

theorem cosineWindow_le_one (t : ℝ) : cosineWindow t ≤ 1 :=
  Real.cos_le_one _

theorem cosineWindow_eq_zero {t : ℝ} (h : 1 ≤ |t|) : cosineWindow t = 0 := by
  rw [cosineWindow, min_eq_left h, mul_one, Real.cos_pi_div_two]

theorem cosineWindow_continuous : Continuous cosineWindow :=
  Real.continuous_cos.comp
    (continuous_const.mul (continuous_const.min continuous_abs))

noncomputable def adjacentGrid (t : ℝ) : Finset ℤ :=
  {⌊t⌋, ⌊t⌋ + 1}

theorem grid_neighbor_of_abs_lt {t : ℝ} {k : ℤ} (hk : |t - (k : ℝ)| < 1) :
    k ∈ adjacentGrid t := by
  let n : ℤ := ⌊t⌋
  have h₀ : (n : ℝ) ≤ t := Int.floor_le t
  have h₁ : t < (n : ℝ) + 1 := Int.lt_floor_add_one t
  have htwo := abs_lt.mp hk
  have hn : n ≤ k := by
    by_contra hn
    have hi : k + 1 ≤ n := by omega
    have hr : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hi
    linarith [htwo.2]
  have hk' : k ≤ n + 1 := by
    by_contra hk'
    have hi : n + 2 ≤ k := by omega
    have hr : (n : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hi
    linarith [htwo.1]
  have he : k = n ∨ k = n + 1 := by omega
  change k ∈ ({n, n+1} : Finset ℤ)
  simpa only [Finset.mem_insert, Finset.mem_singleton] using he

theorem cosineWindow_grid_zero {t : ℝ} {k : ℤ} (hk : k ∉ adjacentGrid t) :
    cosineWindow (t - (k : ℝ)) = 0 := by
  apply cosineWindow_eq_zero
  exact le_of_not_gt (fun h => hk (grid_neighbor_of_abs_lt h))

theorem adjacentGrid_card (t : ℝ) : (adjacentGrid t).card = 2 := by
  have h : (⌊t⌋ : ℤ) ∉ ({⌊t⌋ + 1} : Finset ℤ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [adjacentGrid, Finset.card_insert_of_notMem h, Finset.card_singleton]

theorem cosineWindow_square_partition (t : ℝ) :
    ∑ k ∈ adjacentGrid t, (cosineWindow (t - (k : ℝ)))^2 = 1 := by
  let n : ℤ := ⌊t⌋
  let u : ℝ := t - (n : ℝ)
  have h₀ : (n : ℝ) ≤ t := Int.floor_le t
  have h₁ : t < (n : ℝ) + 1 := Int.lt_floor_add_one t
  have hu₀ : 0 ≤ u := sub_nonneg.mpr h₀
  have hu₁ : u ≤ 1 := by dsimp [u]; linarith
  have hleft : cosineWindow (t - (n : ℝ)) = Real.cos (Real.pi / 2 * u) := by
    change cosineWindow u = _
    rw [cosineWindow, abs_of_nonneg hu₀, min_eq_right hu₁]
  have hright : cosineWindow (t - ((n + 1 : ℤ) : ℝ)) =
      Real.sin (Real.pi / 2 * u) := by
    have ht : t - ((n + 1 : ℤ) : ℝ) = u - 1 := by
      push_cast
      dsimp [u]
      ring
    rw [ht, cosineWindow, abs_of_nonpos (sub_nonpos.mpr hu₁)]
    have hab : -(u - 1) ≤ 1 := by linarith
    rw [min_eq_right hab]
    rw [show Real.pi / 2 * (-(u - 1)) = Real.pi / 2 - Real.pi / 2 * u by ring,
      Real.cos_pi_div_two_sub]
  have hn : n ∉ ({n+1} : Finset ℤ) := by simp only [Finset.mem_singleton]; omega
  change (∑ k ∈ insert n {n+1}, (cosineWindow (t - (k : ℝ)))^2) = 1
  rw [Finset.sum_insert hn, Finset.sum_singleton, hleft, hright, add_comm]
  exact Real.sin_sq_add_cos_sq _

section Tensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A single tensor cosine window at spacing s, centered at integer grid vector k. -/
noncomputable def gridWeight (s : ℝ) (k : ι → ℤ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∏ i, cosineWindow (x i / s - (k i : ℝ))

/-- The finite set of all grid points that can contribute at x, including ties. -/
noncomputable def gridCorners (s : ℝ) (x : EuclideanSpace ℝ ι) : Finset (ι → ℤ) :=
  Fintype.piFinset fun i => adjacentGrid (x i / s)

theorem gridWeight_nonneg (s : ℝ) (k : ι → ℤ) (x : EuclideanSpace ℝ ι) :
    0 ≤ gridWeight s k x := by
  exact Finset.prod_nonneg (fun _ _ => cosineWindow_nonneg _)

theorem gridWeight_continuous (s : ℝ) (k : ι → ℤ) : Continuous (gridWeight s k) := by
  unfold gridWeight
  refine continuous_finset_prod _ (fun i _ => ?_)
  exact cosineWindow_continuous.comp (((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).div_const s).sub continuous_const)

theorem gridWeight_eq_zero {s : ℝ} {x : EuclideanSpace ℝ ι} {k : ι → ℤ}
    (hk : k ∉ gridCorners s x) : gridWeight s k x = 0 := by
  have h : ¬ (∀ i, k i ∈ adjacentGrid (x i / s)) := by
    simpa only [gridCorners, Fintype.mem_piFinset] using hk
  push_neg at h
  obtain ⟨i, hi⟩ := h
  unfold gridWeight
  exact Finset.prod_eq_zero (Finset.mem_univ i) (cosineWindow_grid_zero hi)

theorem gridWeight_square_partition_finite (s : ℝ) (x : EuclideanSpace ℝ ι) :
    ∑ k ∈ gridCorners s x, (gridWeight s k x)^2 = 1 := by
  unfold gridWeight
  simp_rw [← Finset.prod_pow]
  unfold gridCorners
  rw [← Finset.prod_univ_sum (fun i : ι => adjacentGrid (x i / s))
    (fun (i : ι) (z : ℤ) => (cosineWindow (x i / s - (z : ℝ)))^2)]
  simp only [cosineWindow_square_partition, Finset.prod_const_one]

/-- The real entire lattice partition, not a truncation at the corners. -/
theorem gridWeight_square_partition (s : ℝ) (x : EuclideanSpace ℝ ι) :
    ∑' k : ι → ℤ, (gridWeight s k x)^2 = 1 := by
  rw [tsum_eq_sum (s := gridCorners s x)]
  · exact gridWeight_square_partition_finite s x
  · intro k hk
    rw [gridWeight_eq_zero hk, zero_pow (by decide : (2 : ℕ) ≠ 0)]

theorem coordinateInGrid_of_weight_ne_zero
    {s : ℝ} {k : ι → ℤ} {x : EuclideanSpace ℝ ι} (h : gridWeight s k x ≠ 0) (i : ι) :
    |x i / s - (k i : ℝ)| < 1 := by
  by_contra hi
  apply h
  unfold gridWeight
  exact Finset.prod_eq_zero (Finset.mem_univ i) (cosineWindow_eq_zero (le_of_not_gt hi))

theorem gridCell_pair_normSq_le {s : ℝ} (hs : 0 < s) (k : ι → ℤ)
    {x y : EuclideanSpace ℝ ι} (hx : gridWeight s k x ≠ 0) (hy : gridWeight s k y ≠ 0) :
    ‖x - y‖ ^ 2 ≤ (Fintype.card ι : ℝ) * (2 * s)^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : ι, (2 * s)^2 := by
      apply Finset.sum_le_sum
      intro i _
      have hx' := abs_lt.mp (coordinateInGrid_of_weight_ne_zero hx i)
      have hy' := abs_lt.mp (coordinateInGrid_of_weight_ne_zero hy i)
      have hu : (x i - y i) / s < 2 := by rw [sub_div]; linarith [hx'.2, hy'.1]
      have hl : -2 < (x i - y i) / s := by rw [sub_div]; linarith [hx'.1, hy'.2]
      have hu' := (div_lt_iff₀ hs).mp hu
      have hl' := (lt_div_iff₀ hs).mp hl
      have ht : |x i - y i| < 2 * s := abs_lt.mpr (by constructor <;> linarith)
      have hpow := pow_le_pow_left₀ (abs_nonneg (x i - y i)) ht.le 2
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using hpow
    _ = _ := by simp [nsmul_eq_mul]

/-- Squared pair distance over precisely the unordered pairs i < j. -/
noncomputable def collisionSq {N : ℕ} (X : Fin N → EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, ∑ j, if i < j then ‖X i - X j‖ ^ 2 else 0

noncomputable def collisionDistance {N : ℕ} (X : Fin N → EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (collisionSq X)

/-- Uniform grid spacing obtained from δ before choosing the density. -/
noncomputable def reservoirGridSpacing (ι : Type*) [Fintype ι] (N : ℕ) (δ : ℝ) : ℝ :=
  δ / (4 * ((Fintype.card ι : ℝ) + 1) * ((N : ℝ) + 1))

/-- All N positions in a single nonzero cell imply the exact reservoir support. -/
theorem collisionDistance_le_of_commonGridCell {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (k : ι → ℤ) (X : Fin N → EuclideanSpace ℝ ι)
    (hX : ∀ i, gridWeight (reservoirGridSpacing ι N δ) k (X i) ≠ 0) :
    collisionDistance X ≤ δ / 2 := by
  let d : ℝ := Fintype.card ι
  let n : ℝ := N
  let s := reservoirGridSpacing ι N δ
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hs : 0 < s := div_pos hδ (by positivity)
  have hdim : d ≤ (d + 1)^2 := by nlinarith [sq_nonneg d]
  have hpair (i j : Fin N) : ‖X i - X j‖^2 ≤ (2 * s * (d + 1))^2 := by
    calc
      _ ≤ d * (2 * s)^2 := gridCell_pair_normSq_le hs k (hX i) (hX j)
      _ ≤ (d + 1)^2 * (2 * s)^2 := mul_le_mul_of_nonneg_right hdim (sq_nonneg _)
      _ = _ := by ring
  have hsum : collisionSq X ≤ n^2 * (2 * s * (d + 1))^2 := by
    unfold collisionSq
    calc
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, (2 * s * (d + 1))^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        split_ifs
        · exact hpair i j
        · exact sq_nonneg _
      _ = _ := by simp [n, nsmul_eq_mul] <;> ring
  have hn2 : n^2 ≤ (n + 1)^2 := by nlinarith
  have htotal : (n + 1)^2 * (2 * s * (d + 1))^2 = (δ / 2)^2 := by
    have hd' : d + 1 ≠ 0 := by linarith
    have hn' : n + 1 ≠ 0 := by linarith
    change (n + 1)^2 * (2 * (δ / (4 * (d + 1) * (n + 1))) * (d + 1))^2 = _
    field_simp [hd', hn'] <;> ring
  unfold collisionDistance
  calc
    _ ≤ Real.sqrt (n^2 * (2 * s * (d + 1))^2) := Real.sqrt_le_sqrt hsum
    _ ≤ Real.sqrt ((n + 1)^2 * (2 * s * (d + 1))^2) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hn2 (sq_nonneg _))
    _ = _ := by rw [htotal, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]

end Tensor

end FermionicReservoir
