import MetaSEPActualPhaseInterpolation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The literal sine-product weights and finite directional generator

The real positions are the actual lattice position representatives, viewed as
real numbers. An update here is initially unwrapped. Zero collision factors
and the exact two sorted seam formulas are proved separately in this file.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace AsymmetricMETASEP

def rotation (b : ℝ) : ℂ := Complex.exp ((b : ℂ) * Complex.I)

def latticePhase (α x : ℝ) : ℂ := rotation (2 * α * x)

def pairSine (α a b : ℝ) : ℝ := Real.sin (α * (b - a))

def sinePairAt {N : ℕ} (α : ℝ) (a : Fin N → ℝ) (i j : Fin N) : ℝ :=
  if i < j then pairSine α (a i) (a j) else 1

def sineWeight {N : ℕ} (α : ℝ) (a : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N, ∏ j : Fin N, sinePairAt α a i j

def shifted {N : ℕ} (a : Fin N → ℝ) (s : ℝ) (i : Fin N) : Fin N → ℝ :=
  Function.update a i (a i + s)

def sineRatioFactor {N : ℕ} (α s : ℝ) (a : Fin N → ℝ) (i j : Fin N) : ℝ :=
  Real.sin (α * (a i + s - a j)) / Real.sin (α * (a i - a j))

theorem rotation_ne_zero (x : ℝ) : rotation x ≠ 0 := Complex.exp_ne_zero _

theorem rotation_add (x y : ℝ) : rotation (x + y) = rotation x * rotation y := by
  unfold rotation
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

theorem rotation_zero : rotation 0 = 1 := by simp [rotation]

private theorem rotation_pow (x : ℝ) (k : ℕ) : rotation x ^ k = rotation (x * k) := by
  induction k with
  | zero => simp [rotation_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← rotation_add]
    push_cast
    congr 1
    ring

theorem latticePhase_add (α x y : ℝ) :
    latticePhase α (x + y) = latticePhase α x * latticePhase α y := by
  unfold latticePhase
  rw [← rotation_add]
  congr 1
  ring

private theorem rotation_gap (b : ℝ) :
    rotation b - rotation (-b) = (2 : ℂ) * Complex.I * (Real.sin b : ℂ) := by
  unfold rotation
  rw [Complex.ofReal_neg, Complex.ofReal_sin, Complex.sin]
  calc
    _ = (Complex.exp (-(b : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)) *
        (-1) := by ring
    _ = (Complex.exp (-(b : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)) *
        (Complex.I * Complex.I) := by rw [Complex.I_mul_I]
    _ = _ := by ring

theorem lattice_phase_difference (α x y : ℝ) :
    latticePhase α x - latticePhase α y =
      ((2 : ℂ) * Complex.I) * rotation (α * (x + y)) * (Real.sin (α * (x - y)) : ℂ) := by
  unfold latticePhase
  rw [show 2 * α * x = α * (x + y) + α * (x - y) by ring,
    show 2 * α * y = α * (x + y) + -(α * (x - y)) by ring,
    rotation_add, rotation_add, ← mul_sub, rotation_gap]
  ring

theorem sine_pair_positive (α L x y : ℝ) (hα : 0 < α) (hαL : α * L = Real.pi)
    (hx : 0 ≤ x) (hy : y < L) (hxy : x < y) : 0 < pairSine α x y := by
  unfold pairSine
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos hα (sub_pos.mpr hxy)
  · rw [← hαL]
    exact mul_lt_mul_of_pos_left (by linarith) hα

theorem actual_sine_weight_positive {N : ℕ} (α L : ℝ) (a : Fin N → ℝ)
    (hα : 0 < α) (hαL : α * L = Real.pi)
    (ha : StrictMono a) (h0 : ∀ i, 0 ≤ a i) (hL : ∀ i, a i < L) :
    0 < sineWeight α a := by
  unfold sineWeight
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  by_cases hij : i < j
  · simpa [sinePairAt, hij] using sine_pair_positive α L (a i) (a j) hα hαL (h0 i) (hL j) (ha hij)
  · simp [sinePairAt, hij]

theorem actual_phases_injective {N : ℕ} (α L : ℝ) (a : Fin N → ℝ)
    (hα : 0 < α) (hαL : α * L = Real.pi)
    (ha : StrictMono a) (h0 : ∀ i, 0 ≤ a i) (hL : ∀ i, a i < L) :
    Function.Injective (fun i => latticePhase α (a i)) := by
  have hn (i j : Fin N) (hij : i < j) : latticePhase α (a j) - latticePhase α (a i) ≠ 0 := by
    have hs := sine_pair_positive α L (a i) (a j) hα hαL (h0 i) (hL j) (ha hij)
    rw [lattice_phase_difference]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (rotation_ne_zero _)) (by exact_mod_cast hs.ne')
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (hn i j hij (sub_eq_zero.mpr h.symm))
  · exact hij
  · exact False.elim (hn j i hij (sub_eq_zero.mpr h))

private theorem finite_product_quotient {ι : Type*} (S : Finset ι) (f g : ι → ℝ) :
    (∏ i ∈ S, f i) / (∏ i ∈ S, g i) = ∏ i ∈ S, f i / g i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    simp only [Finset.prod_insert ha]
    rw [← ih]
    exact mul_div_mul_comm _ _ _ _

private theorem ordered_pair_nonzero {N : ℕ} (α L : ℝ) (a : Fin N → ℝ)
    (hα : 0 < α) (hαL : α * L = Real.pi) (ha : StrictMono a)
    (h0 : ∀ i, 0 ≤ a i) (hL : ∀ i, a i < L) (i j : Fin N) :
    sinePairAt α a i j ≠ 0 := by
  unfold sinePairAt
  split_ifs with hij
  · exact (sine_pair_positive α L (a i) (a j) hα hαL (h0 i) (hL j) (ha hij)).ne'
  · norm_num

private theorem sine_reverse_pair (α x y : ℝ) :
    pairSine α x y = -(Real.sin (α * (x - y))) := by
  unfold pairSine
  rw [show α * (y - x) = -(α * (x - y)) by ring, Real.sin_neg]

/-- Only the pairs involving the moved particle survive in the quotient.
The separate upper and lower index sets have the same signed sine ratio. -/
theorem actual_sine_weight_move_ratio {N : ℕ} (α L s : ℝ) (a : Fin N → ℝ) (i : Fin N)
    (hα : 0 < α) (hαL : α * L = Real.pi) (ha : StrictMono a)
    (h0 : ∀ j, 0 ≤ a j) (hL : ∀ j, a j < L) :
    sineWeight α (shifted a s i) / sineWeight α a =
      ∏ j ∈ Finset.univ.erase i, sineRatioFactor α s a i j := by
  classical
  let b := shifted a s i
  let f := sineRatioFactor α s a i
  have hbI : b i = a i + s := Function.update_self _ _ _
  have hbN (k : Fin N) (hk : k ≠ i) : b k = a k := Function.update_of_ne hk _ _
  have hterm (j k : Fin N) :
      sinePairAt α b j k / sinePairAt α a j k =
        (if k = i then (if j < i then f j else 1) else 1) *
        (if j = i then (if i < k then f k else 1) else 1) := by
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · subst k
        simp [sinePairAt]
      · by_cases hki : i < k
        · have hb := hbN k hk
          simp only [sinePairAt, if_pos hki, hbI, hb, if_neg hk, if_pos rfl, one_mul]
          rw [sine_reverse_pair, sine_reverse_pair] <;> simp [f, sineRatioFactor]
        · simp [sinePairAt, hk, hki]
    · by_cases hk : k = i
      · subst k
        by_cases hji : j < i
        · simp only [sinePairAt, if_pos hji, hbI, hbN j hj, if_pos rfl, if_neg hj, mul_one] <;>
            rfl
        · simp [sinePairAt, hj, hji]
      · have he : sinePairAt α b j k = sinePairAt α a j k := by
          simp only [sinePairAt, hbN j hj, hbN k hk]
        rw [he, div_self (ordered_pair_nonzero α L a hα hαL ha h0 hL j k)]
        simp [hk, hj]
  let u : Fin N → ℝ := fun j => if j < i then f j else 1
  let v : Fin N → ℝ := fun k => if i < k then f k else 1
  have hu (j : Fin N) : (∏ k : Fin N, if k = i then u j else 1) = u j := by
    have h : (∏ k : Fin N, if k = i then u j else 1) = (if i = i then u j else 1) := by
      refine Finset.prod_eq_single_of_mem i (Finset.mem_univ i) ?_
      intro k _ hk
      simp [hk]
    simpa only [if_pos rfl] using h
  have hv : (∏ j : Fin N, (∏ k : Fin N, if j = i then v k else 1)) = ∏ k : Fin N, v k := by
    have h : (∏ j : Fin N, (∏ k : Fin N, if j = i then v k else 1)) =
        ∏ k : Fin N, if i = i then v k else 1 := by
      refine Finset.prod_eq_single_of_mem i (Finset.mem_univ i) ?_
      intro j _ hj
      simp [hj]
    simpa only [if_pos rfl] using h
  have hdiag : (u i * v i) = 1 := by simp [u, v]
  have hprod (j : Fin N) (hj : j ∈ (Finset.univ : Finset (Fin N)).erase i) :
      u j * v j = f j := by
    rcases lt_trichotomy j i with h | h | h
    · simp [u, v, h, not_lt_of_ge h.le]
    · exact False.elim ((Finset.mem_erase.mp hj).1 h)
    · simp [u, v, h, not_lt_of_ge h.le]
  calc
    _ = ∏ j : Fin N, ∏ k : Fin N, sinePairAt α b j k / sinePairAt α a j k := by
      unfold sineWeight
      rw [finite_product_quotient]
      apply Finset.prod_congr rfl
      intro j _
      exact finite_product_quotient _ _ _
    _ = ∏ j : Fin N, (∏ k : Fin N, if k = i then u j else 1) *
        (∏ k : Fin N, if j = i then v k else 1) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun k _ => hterm j k)
    _ = (∏ j : Fin N, u j) * ∏ k : Fin N, v k := by
      rw [Finset.prod_mul_distrib, hv]
      simp only [hu]
    _ = ∏ j : Fin N, (u j * v j) := (Finset.prod_mul_distrib).symm
    _ = ∏ j ∈ Finset.univ.erase i, f j := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => u j * v j) (Finset.mem_univ i), hdiag, one_mul]
      exact Finset.prod_congr rfl hprod

private theorem node_step_ratio_factor (α s x y : ℝ) (hn : Real.sin (α * (x - y)) ≠ 0) :
    (latticePhase α s * latticePhase α x - latticePhase α y) /
        (latticePhase α x - latticePhase α y) =
      rotation (α * s) * ((Real.sin (α * (x + s - y)) / Real.sin (α * (x - y)) : ℝ) : ℂ) := by
  rw [← latticePhase_add, lattice_phase_difference, lattice_phase_difference]
  have hp : rotation (α * (s + x + y)) =
      rotation (α * s) * rotation (α * (x + y)) := by
    rw [← rotation_add]
    congr 1
    ring
  rw [hp, show s + x - y = x + s - y by ring]
  push_cast
  have hs : (Real.sin (α * (x - y)) : ℂ) ≠ 0 := by exact_mod_cast hn
  field_simp [Complex.I_ne_zero, rotation_ne_zero, hs] <;> ring

/-- Exact phase correction between the sorted physical sine weights and the
interpolation's complex node weights, with either signed lattice step. -/
theorem actual_sine_to_phase_ratio {N : ℕ} (α L s : ℝ) (a : Fin N → ℝ) (i : Fin N)
    (hα : 0 < α) (hαL : α * L = Real.pi) (ha : StrictMono a)
    (h0 : ∀ j, 0 ≤ a j) (hL : ∀ j, a j < L) :
    ((sineWeight α (shifted a s i) / sineWeight α a : ℝ) : ℂ) =
      rotation (-(α * s * ((N : ℝ) - 1))) *
        nodeRatio (fun j => latticePhase α (a j)) (latticePhase α s) i := by
  have hs (j : Fin N) (hj : j ∈ (Finset.univ : Finset (Fin N)).erase i) :
      Real.sin (α * (a i - a j)) ≠ 0 := by
    have hj' := (Finset.mem_erase.mp hj).1
    rcases lt_trichotomy j i with hjle | he | hile
    · exact (sine_pair_positive α L (a j) (a i) hα hαL (h0 j) (hL i) (ha hjle)).ne'
    · exact False.elim (hj' he)
    · rw [show α * (a i - a j) = -(α * (a j - a i)) by ring, Real.sin_neg]
      exact neg_ne_zero.mpr (sine_pair_positive α L (a i) (a j) hα hαL (h0 i) (hL j) (ha hile)).ne'
  let S := (Finset.univ : Finset (Fin N)).erase i
  have hp : nodeRatio (fun j => latticePhase α (a j)) (latticePhase α s) i =
      (rotation (α * s) ^ S.card) * ∏ j ∈ S, (sineRatioFactor α s a i j : ℂ) := by
    unfold nodeRatio
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    simpa only [sineRatioFactor] using node_step_ratio_factor α s (a i) (a j) (hs j hj)
  have hc : S.card + 1 = N := by
    simpa only [S, Finset.card_univ, Fintype.card_fin] using
      Finset.card_erase_add_one (Finset.mem_univ i)
  have hcR : (S.card : ℝ) = (N : ℝ) - 1 := by
    have hcc : (S.card : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hc
    linarith
  have hcast : ((∏ j ∈ S, sineRatioFactor α s a i j : ℝ) : ℂ) =
      ∏ j ∈ S, (sineRatioFactor α s a i j : ℂ) := by
    simpa only [Complex.ofRealHom_eq_coe] using map_prod Complex.ofRealHom (sineRatioFactor α s a i) S
  rw [actual_sine_weight_move_ratio α L s a i hα hαL ha h0 hL]
  change ((∏ j ∈ S, sineRatioFactor α s a i j : ℝ) : ℂ) = _
  rw [hcast, hp, rotation_pow, hcR, ← mul_assoc, ← rotation_add, neg_add_cancel, rotation_zero, one_mul]

/-- The actual unwrapped summands of the finite continuous-time generator.
Canonical seam moves give the same summands by the separate seam tests below. -/
def rawDirectionalGenerator {N : ℕ} (α s : ℝ) (a : Fin N → ℝ) (γ z : ℂ) : ℂ :=
  ∑ i : Fin N, γ * ((sineWeight α (shifted a s i) / sineWeight α a : ℝ) : ℂ) *
    (phaseProduct (fun j => latticePhase α (shifted a s i j)) 1 z -
      phaseProduct (fun j => latticePhase α (a j)) 1 z)

theorem literal_directional_phase_generator {N : ℕ} (α L s : ℝ) (a : Fin N → ℝ)
    (hα : 0 < α) (hαL : α * L = Real.pi) (ha : StrictMono a)
    (h0 : ∀ j, 0 ≤ a j) (hL : ∀ j, a j < L) (γ z : ℂ) :
    rawDirectionalGenerator α s a γ z =
      γ * rotation (-(α * s * ((N : ℝ) + 1))) *
        (phaseProduct (fun j => latticePhase α (a j)) 1 z -
          phaseProduct (fun j => latticePhase α (a j)) (latticePhase α s) z) := by
  classical
  let u := fun j => latticePhase α (a j)
  let δ := latticePhase α s
  let c := rotation (-(α * s * ((N : ℝ) - 1)))
  have hδ : δ ≠ 0 := rotation_ne_zero _
  have hc : c / δ = rotation (-(α * s * ((N : ℝ) + 1))) := by
    change Complex.exp (((-(α * s * ((N : ℝ) - 1)) : ℝ) : ℂ) * Complex.I) /
      Complex.exp (((2 * α * s : ℝ) : ℂ) * Complex.I) = _
    unfold rotation
    rw [← Complex.exp_sub]
    congr 1
    push_cast
    ring
  have hphase (i : Fin N) :
      (fun j => latticePhase α (shifted a s i j)) = Function.update u i (δ * u i) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [shifted, Function.update_self, u, δ]
      rw [latticePhase_add, mul_comm]
    · simp [shifted, u, Function.update_of_ne hj]
  calc
    _ = ∑ i : Fin N, γ * (c * nodeRatio u δ i) *
        (phaseProduct (Function.update u i (δ * u i)) 1 z - phaseProduct u 1 z) := by
      unfold rawDirectionalGenerator
      apply Finset.sum_congr rfl
      intro i _
      rw [hphase i, actual_sine_to_phase_ratio α L s a i hα hαL ha h0 hL]
    _ = γ * (c / δ) * (phaseProduct u 1 z - phaseProduct u δ z) :=
      exact_weighted_phase_update u (fun _ => rotation_ne_zero _)
        (actual_phases_injective α L a hα hαL ha h0 hL) δ z c γ hδ
    _ = _ := by rw [hc]

end AsymmetricMETASEP
