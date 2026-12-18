import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open scoped BigOperators ComplexConjugate
namespace VirasoroCritical
/-- Real signed Fourier coefficient after symmetrizing the matrix in §3. -/
def transportCoeff (k l : ℤ) : ℝ := |(k:ℝ)| * l - |(l:ℝ)| * k

theorem same_sign_cancel (k l : ℤ)
    (h : (0 ≤ k ∧ 0 ≤ l) ∨ (k ≤ 0 ∧ l ≤ 0)) :
    transportCoeff k l = 0 := by
  rcases h with ⟨hk,hl⟩ | ⟨hk,hl⟩
  · unfold transportCoeff
    rw [abs_of_nonneg (by exact_mod_cast hk), abs_of_nonneg (by exact_mod_cast hl)]
    ring
  · unfold transportCoeff
    rw [abs_of_nonpos (by exact_mod_cast hk), abs_of_nonpos (by exact_mod_cast hl)]
    ring

theorem opposite_sign_coeff (k j : ℕ) :
    transportCoeff (k:ℤ) (-(j:ℤ)) = -2 * (k:ℝ) * j := by
  unfold transportCoeff
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg k), abs_neg, abs_of_nonneg (Nat.cast_nonneg j)]
  ring

theorem real_part_swapped_term (u b : ℤ → ℂ)
    (real_u : ∀ n, u (-n) = conj (u n)) (k l : ℤ) :
    ((Complex.I * (Complex.ofReal (|(l:ℝ)|)) * (k:ℂ)) * conj (b l) * u (l-k) * b k).re =
    (-(Complex.I * (Complex.ofReal (|(l:ℝ)|)) * (k:ℂ)) * conj (b k) * u (k-l) * b l).re := by
  rw [show l-k = -(k-l) by ring, real_u]
  rw [← Complex.conj_re ((Complex.I * (Complex.ofReal (|(l:ℝ)|)) * (k:ℂ)) *
    conj (b l) * conj (u (k-l)) * b k)]
  have hi : star Complex.I = -Complex.I := Complex.conj_I
  have hl : star (Complex.ofReal (|(l:ℝ)|)) = Complex.ofReal (|(l:ℝ)|) := Complex.conj_ofReal _
  simp only [map_mul, map_intCast, starRingEnd_apply, star_star, hi, hl]
  congr 1
  ring
#print axioms real_part_swapped_term
end VirasoroCritical

namespace VirasoroCritical
def transportEntry (u b : ℤ → ℂ) (k l : ℤ) : ℂ :=
  (Complex.I * Complex.ofReal (|(k:ℝ)|) * (l:ℂ)) *
    conj (b k) * u (k-l) * b l

noncomputable def transportSymEntry (u b : ℤ → ℂ) (k l : ℤ) : ℂ :=
  (Complex.I * Complex.ofReal (transportCoeff k l / 2)) *
    conj (b k) * u (k-l) * b l

theorem entry_symmetry (u b : ℤ → ℂ)
    (hr : ∀ n, u (-n) = conj (u n)) (k l : ℤ) :
    (transportEntry u b k l).re + (transportEntry u b l k).re =
      2 * (transportSymEntry u b k l).re := by
  rw [show (transportEntry u b l k).re =
      (-(Complex.I * (Complex.ofReal (|(l:ℝ)|)) * (k:ℂ)) *
       conj (b k) * u (k-l) * b l).re from real_part_swapped_term u b hr k l]
  rw [← Complex.add_re]
  have he : transportEntry u b k l +
      -(Complex.I * Complex.ofReal (|(l:ℝ)|) * (k:ℂ)) * conj (b k) * u (k-l) * b l =
         2 * transportSymEntry u b k l := by
    unfold transportEntry transportSymEntry transportCoeff
    push_cast
    ring
  rw [he, Complex.mul_re]
  simp

/-- Exact symmetrization for any common Galerkin window, with diagonal and
same-sign cancellation. This is a step toward the smooth Fourier bridge. -/
theorem finite_window_symmetrization (s : Finset ℤ) (u b : ℤ → ℂ)
    (hr : ∀ n, u (-n) = conj (u n)) :
    ∑ k ∈ s, ∑ l ∈ s, (transportEntry u b k l).re =
      ∑ k ∈ s, ∑ l ∈ s, (transportSymEntry u b k l).re := by
  have hEq : (∑ k ∈ s, ∑ l ∈ s, ((transportEntry u b k l).re +
             (transportEntry u b l k).re)) =
      ∑ k ∈ s, ∑ l ∈ s, 2 * (transportSymEntry u b k l).re := by
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro l hl
    exact entry_symmetry u b hr k l
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hEq
  rw [Finset.sum_comm (f := fun k l => (transportEntry u b l k).re)] at hEq
  linarith
#print axioms finite_window_symmetrization
end VirasoroCritical

namespace VirasoroCritical
theorem antidiagonal_hilbert_schmidt_weight (N : ℕ) :
    (∑ k ∈ Finset.range N, (k:ℝ) * ((N:ℝ)-k)) ≤ (N:ℝ)^3 := by
  calc
    _ ≤ ∑ _k ∈ Finset.range N, (N:ℝ)^2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hkn : (k:ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hk))
      have hk0 : 0 ≤ (k:ℝ) := by positivity
      have hN0 : 0 ≤ (N:ℝ) := by positivity
      have H := mul_le_mul hkn (show (N:ℝ)-k ≤ N by linarith)
        (sub_nonneg.mpr hkn) hN0
      simpa [pow_two] using H
    _ = _ := by simp; ring
#print axioms antidiagonal_hilbert_schmidt_weight
end VirasoroCritical

namespace VirasoroCritical
open Finset
theorem quadrant_hilbert_schmidt_sq (m : ℕ) (c : ℕ → ℝ) :
    (∑ p ∈ (Icc 1 m).product (Icc 1 m),
      (p.1:ℝ) * (p.2:ℝ) * (c (p.1+p.2))^2) ≤
      ∑ N ∈ range (2*m+1), (N:ℝ)^3 * (c N)^2 := by
  classical
  let s : Finset (ℕ × ℕ) := (Icc 1 m).product (Icc 1 m)
  let f := fun p : ℕ × ℕ => p.1+p.2
  let g := fun p : ℕ × ℕ => (p.1:ℝ) * (p.2:ℝ) * (c (f p))^2
  have hs (p : ℕ × ℕ) (hp : p ∈ s) : f p ∈ range (2*m+1) := by
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    have h1' := (mem_Icc.mp h1).2
    have h2' := (mem_Icc.mp h2).2
    apply mem_range.mpr
    dsimp [f]
    omega
  change ∑ p ∈ s, g p ≤ _
  rw [← sum_fiberwise_of_maps_to hs g]
  apply sum_le_sum
  intro N hN
  let fiber := s.filter fun p => f p = N
  let w := fun k : ℕ => (k:ℝ)*((N:ℝ)-k)*(c N)^2
  have hmem (p : ℕ × ℕ) (hp : p ∈ fiber) : p.1 < N := by
    have hfp := (mem_filter.mp hp).2
    have hp2 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).2).1
    dsimp [f] at hfp
    omega
  have hh : (∑ p ∈ fiber, g p) = ∑ k ∈ fiber.image Prod.fst, w k := by
    apply sum_bij (fun p _ => p.1)
    · intro p hp
      exact mem_image_of_mem Prod.fst hp
    · intro p hp q hq he
      have hfp := (mem_filter.mp hp).2
      have hfq := (mem_filter.mp hq).2
      dsimp [f] at hfp hfq
      exact Prod.ext he (by omega)
    · intro k hk
      obtain ⟨p,hp,he⟩ := mem_image.mp hk; exact ⟨p,hp,he⟩
    · intro p hp
      have hf := (mem_filter.mp hp).2
      have hf' : (p.1:ℝ)+(p.2:ℝ) = N := by exact_mod_cast hf
      dsimp [g, w]
      rw [hf]
      congr 2
      linarith
  change (∑ p ∈ fiber, g p) ≤ _
  rw [hh]
  calc
    _ ≤ ∑ k ∈ range N, w k := sum_le_sum_of_subset_of_nonneg
      (by intro k hk; obtain ⟨p,hp,rfl⟩ := mem_image.mp hk; exact mem_range.mpr (hmem p hp))
      (by
        intro k hk _
        have hk' : (k:ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt (mem_range.mp hk))
        dsimp [w]
        exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hk')) (sq_nonneg _))
    _ = (∑ k ∈ range N, (k:ℝ)*((N:ℝ)-k)) * (c N)^2 := by simp [w, sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (antidiagonal_hilbert_schmidt_weight N) (sq_nonneg _)
#print axioms quadrant_hilbert_schmidt_sq
end VirasoroCritical

namespace VirasoroCritical
open Finset
theorem quadrant_bound (m : ℕ) (c x y : ℕ → ℝ) :
    (∑ p ∈ (Icc 1 m).product (Icc 1 m),
      (Real.sqrt ((p.1:ℝ)*(p.2:ℝ)) * (c (p.1+p.2))) * (x p.1 * y p.2)) ≤
    Real.sqrt (∑ N ∈ range (2*m+1), (N:ℝ)^3 * (c N)^2) *
      Real.sqrt ((∑ k ∈ Icc 1 m, x k ^ 2) * (∑ j ∈ Icc 1 m, y j ^ 2)) := by
  let s := (Icc 1 m).product (Icc 1 m)
  let f := fun p : ℕ × ℕ => Real.sqrt ((p.1:ℝ)*(p.2:ℝ)) * (c (p.1+p.2))
  let g := fun p : ℕ × ℕ => x p.1 * y p.2
  change ∑ p ∈ s, f p * g p ≤ _
  refine (Real.sum_mul_le_sqrt_mul_sqrt s f g).trans ?_
  apply mul_le_mul
  · apply Real.sqrt_le_sqrt
    have H := quadrant_hilbert_schmidt_sq m c
    convert H using 1
    apply sum_congr rfl
    intro p hp
    dsimp [f]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  · apply le_of_eq
    congr 1
    simp only [g, s, mul_pow]
    rw [Finset.product_eq_sprod, Finset.sum_product' _ _ (fun k j => x k ^ 2 * y j ^ 2), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mul_sum]
  all_goals positivity
#print axioms quadrant_bound
end VirasoroCritical

namespace VirasoroCritical
open Finset
/-- No Galerkin cutoff remains in the positive-quadrant Hilbert–Schmidt
estimate. Index zero makes no contribution in either axis. -/
theorem infinite_quadrant_bound (c x y : ℕ → ℝ)
    (hc0 : ∀ n, 0 ≤ c n) (hx0 : ∀ n, 0 ≤ x n) (hy0 : ∀ n, 0 ≤ y n)
    (hc : Summable fun n : ℕ => (n:ℝ)^3*(c n)^2)
    (hx : Summable fun n : ℕ => x n ^ 2)
    (hy : Summable fun n : ℕ => y n ^ 2) :
    let F := fun p : ℕ×ℕ => (Real.sqrt ((p.1:ℝ)*p.2)*c (p.1+p.2))*(x p.1*y p.2)
    Summable F ∧ (∑' p, F p) ≤
      Real.sqrt (∑' n : ℕ, (n:ℝ)^3*(c n)^2) *
        Real.sqrt ((∑' n, x n ^ 2)*(∑' n, y n ^ 2)) := by
  classical
  dsimp only
  let F := fun p : ℕ×ℕ => (Real.sqrt ((p.1:ℝ)*p.2)*c (p.1+p.2))*(x p.1*y p.2)
  let C := Real.sqrt (∑' n : ℕ, (n:ℝ)^3*(c n)^2) *
        Real.sqrt ((∑' n, x n ^ 2)*(∑' n, y n ^ 2))
  have hF (p) : 0 ≤ F p := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hc0 _)) (mul_nonneg (hx0 _) (hy0 _))
  have hfinite (s : Finset (ℕ×ℕ)) : ∑ p ∈ s, F p ≤ C := by
    let m := s.sup (fun p => max p.1 p.2)
    let z := s.filter (fun p => p.1 = 0 ∨ p.2 = 0)
    let a := s.filter (fun p => ¬ (p.1 = 0 ∨ p.2 = 0))
    have hzero : ∑ p ∈ z, F p = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      rcases (mem_filter.mp hp).2 with h | h
      · simp [F,h]
      · simp [F,h]
    have hsa : a ⊆ (Icc 1 m).product (Icc 1 m) := by
      intro p hp
      have hm : max p.1 p.2 ≤ m := le_sup (f := fun p => max p.1 p.2) ((mem_filter.mp hp).1)
      have hn := (mem_filter.mp hp).2
      rw [not_or] at hn
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, (le_max_left _ _).trans hm⟩,
                              mem_Icc.mpr ⟨by omega, (le_max_right _ _).trans hm⟩⟩
    have he : (∑ p ∈ z, F p) + (∑ p ∈ a, F p) = ∑ p ∈ s, F p :=
      sum_filter_add_sum_filter_not _ _ _
    rw [hzero,zero_add] at he
    rw [← he]
    refine (sum_le_sum_of_subset_of_nonneg hsa (fun i _ _ => hF i)).trans ?_
    refine (quadrant_bound m c x y).trans ?_
    apply mul_le_mul
    · exact Real.sqrt_le_sqrt (hc.sum_le_tsum _ fun _ _ => by positivity)
    · apply Real.sqrt_le_sqrt
      exact mul_le_mul (hx.sum_le_tsum _ fun _ _ => by positivity)
        (hy.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
        (tsum_nonneg fun _ => by positivity)
    · positivity
    · positivity
  have hs : Summable F := summable_of_sum_le hF hfinite
  exact ⟨hs,hs.tsum_le_of_sum_le hfinite⟩
#print axioms infinite_quadrant_bound
end VirasoroCritical

namespace VirasoroCritical

theorem transport_abs_summable (u b : ℤ → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hu : ∀ n, ‖u n‖ ≤ C)
    (hb : Summable (fun n : ℤ => |(n:ℝ)| * ‖b n‖)) :
    Summable (fun p : ℤ×ℤ => ‖transportEntry u b p.1 p.2‖) := by
  let w : ℤ → ℝ := fun n => |(n:ℝ)| * ‖b n‖
  have h : Summable (fun p : ℤ×ℤ => w p.1 * w p.2) :=
    hb.mul_of_nonneg hb (fun n => mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (fun n => mul_nonneg (abs_nonneg _) (norm_nonneg _))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) (h.mul_right C)
  simp only [transportEntry, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_abs, Complex.norm_intCast, Complex.norm_conj]
  calc
    _ = (w p.1 * w p.2) * ‖u (p.1-p.2)‖ := by dsimp [w]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hu _) (by dsimp [w]; positivity)

set_option maxHeartbeats 1000000 in
theorem infinite_transport_symmetrization (u b : ℤ → ℂ)
    (hr : ∀ n, u (-n) = conj (u n))
    (ha : Summable (fun p : ℤ×ℤ => ‖transportEntry u b p.1 p.2‖)) :
    Summable (fun p : ℤ×ℤ => (transportSymEntry u b p.1 p.2).re) ∧
    (∑' p : ℤ×ℤ, (transportEntry u b p.1 p.2).re) =
      ∑' p : ℤ×ℤ, (transportSymEntry u b p.1 p.2).re := by
  let f := fun p : ℤ×ℤ => (transportEntry u b p.1 p.2).re
  let g := fun p : ℤ×ℤ => (transportEntry u b p.2 p.1).re
  let s := fun p : ℤ×ℤ => (transportSymEntry u b p.1 p.2).re
  have hf : Summable f := Complex.reCLM.summable ha.of_norm
  have hg : Summable g := (Equiv.prodComm ℤ ℤ).summable_iff.mpr hf
  have he : ∀ p, f p + g p = 2 * s p := fun p => entry_symmetry u b hr p.1 p.2
  have hs : Summable s := by
    refine ((hf.add hg).div_const 2).congr fun p => ?_
    rw [he]
    ring
  refine ⟨hs,?_⟩
  have heq : (∑' p, (f p + g p)) = (∑' p, 2 * s p) := tsum_congr he
  rw [hf.tsum_add hg, hs.tsum_mul_left] at heq
  have hsw : (∑' p, g p) = ∑' p, f p := (Equiv.prodComm ℤ ℤ).tsum_eq f
  rw [hsw] at heq
  exact (by linarith only [heq] : (∑' p, f p) = ∑' p, s p)
#print axioms transport_abs_summable
#print axioms infinite_transport_symmetrization
end VirasoroCritical
