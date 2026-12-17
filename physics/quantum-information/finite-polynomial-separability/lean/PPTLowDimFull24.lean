import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Int
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Instances.Matrix
import GroupedAtoms
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Tactic.NoncommRing
import GroupedAtoms
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

open scoped Matrix ComplexOrder
namespace ChenDokovic
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev M24 (ι : Type*) := Matrix ι ι ℂ

theorem trace_adjoint_commutator_power24 (A : M24 ι) (n : ℕ) :
    Matrix.trace (A^n * (Aᴴ*A - A*Aᴴ)) = 0 := by
  rw [mul_sub, Matrix.trace_sub, sub_eq_zero]
  calc
    Matrix.trace ((A : M24 ι)^n * (Aᴴ*A)) =
        Matrix.trace (A * (A^n*Aᴴ)) := by
      rw [← mul_assoc, Matrix.trace_mul_comm (A^n*Aᴴ) A]
    _ = Matrix.trace (A^n*(A*Aᴴ)) := by
      rw [← mul_assoc, ← pow_succ', pow_succ, mul_assoc]

theorem almostNormal_pencil_moment24 (B Q R : M24 ι) (t : ℝ)
    (h : Bᴴ*B - B*Bᴴ = Q-R) (n : ℕ) :
    Matrix.trace ((B + (t : ℂ) • Bᴴ)^n * Q) =
      Matrix.trace ((B + (t : ℂ) • Bᴴ)^n * R) := by
  let z : ℂ := t
  let A := B + z • Bᴴ
  have hz : star z = z := Complex.conj_ofReal t
  have hA : Aᴴ = Bᴴ + z • B := by simp [A,hz]
  have hcom : Aᴴ*A - A*Aᴴ = (1-z*z) • (Bᴴ*B - B*Bᴴ) := by
    rw [hA]
    dsimp [A]
    simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      sub_smul,one_smul,smul_sub]
    abel
  change Matrix.trace (A^n*Q) = Matrix.trace (A^n*R)
  by_cases h0 : 1-z*z = 0
  · have hdense : ∀ w : ℂ, star w=w → 1-w*w≠0 → 
        Matrix.trace ((B + w • Bᴴ)^n * Q) =
        Matrix.trace ((B + w • Bᴴ)^n * R) := by
      intro w hw hne
      let C := B + w • Bᴴ
      have hC : Cᴴ = Bᴴ + w • B := by simp [C,hw]
      have hc : Cᴴ*C - C*Cᴴ = (1-w*w) • (Bᴴ*B - B*Bᴴ) := by
        rw [hC]
        dsimp [C]
        simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
          sub_smul,one_smul,smul_sub]
        abel
      have H := trace_adjoint_commutator_power24 C n
      rw [hc,h,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,mul_sub,Matrix.trace_sub] at H
      exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hne)
    -- The two degenerate parameters are filled below by continuity.
    have hc : Continuous fun s : ℝ =>
        Matrix.trace ((B + (s : ℂ) • Bᴴ)^n * Q) -
        Matrix.trace ((B + (s : ℂ) • Bᴴ)^n * R) := by fun_prop
    have hh : ∀ s : ℝ, s ≠ 1 → s ≠ -1 →
        Matrix.trace ((B + (s : ℂ) • Bᴴ)^n * Q) -
        Matrix.trace ((B + (s : ℂ) • Bᴴ)^n * R) = 0 := by
      intro s h₁ h₂
      apply sub_eq_zero.mpr
      refine hdense _ (Complex.conj_ofReal s) ?_
      intro hz'
      have hw : 1-s*s = 0 := by exact_mod_cast hz'
      have hf : (s-1)*(s+1) = 0 := by linear_combination -hw
      rcases mul_eq_zero.mp hf with k|k
      · exact h₁ (sub_eq_zero.mp k)
      · exact h₂ (eq_neg_of_add_eq_zero_left k)
    have hden : Dense ({(1 : ℝ), -1}ᶜ) := by
      convert (dense_compl_singleton (1 : ℝ)).inter_of_isOpen_right
        (dense_compl_singleton (-1 : ℝ)) isOpen_compl_singleton using 1
      ext r
      simp [not_or]
    have hek : ∀ s : ℝ,
        Matrix.trace ((B + (s : ℂ) • Bᴴ)^n * Q) -
        Matrix.trace ((B + (s : ℂ) • Bᴴ)^n * R) = 0 :=
      fun s => (isClosed_eq hc continuous_const).closure_subset_iff.mpr
        (fun r hr => by
          have hp : r ≠ 1 ∧ r ≠ -1 := by simpa [not_or] using hr
          exact hh r hp.1 hp.2)
        (hden s)
    exact sub_eq_zero.mp (hek t)
  · have H := trace_adjoint_commutator_power24 A n
    rw [hcom,h,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,mul_sub,Matrix.trace_sub] at H
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left h0)

theorem almostNormal_rankOne_pencil_moment24
    (B : M24 ι) (x y : ι → ℂ) (t : ℝ)
    (h : Bᴴ*B - B*Bᴴ = rankOne y - rankOne x) (n : ℕ) :
    star y ⬝ᵥ ((B + (t : ℂ) • Bᴴ)^n *ᵥ y) =
      star x ⬝ᵥ ((B + (t : ℂ) • Bᴴ)^n *ᵥ x) := by
  have H := almostNormal_pencil_moment24 B (rankOne y) (rankOne x) t h n
  change Matrix.trace ((B + (t : ℂ) • Bᴴ)^n * Matrix.vecMulVec y (star y)) =
    Matrix.trace ((B + (t : ℂ) • Bᴴ)^n * Matrix.vecMulVec x (star x)) at H
  simpa only [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm] using H

#print axioms almostNormal_rankOne_pencil_moment24
#print axioms almostNormal_pencil_moment24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix
open Polynomial
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def binaryWords24 : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (binaryWords24 n).map (false :: ·) ++ (binaryWords24 n).map (true :: ·)

noncomputable def binaryWordMatrix24 (B C : M24 ι) : List Bool → M24 ι
  | [] => 1
  | f::w => (if f then C else B) * binaryWordMatrix24 B C w

theorem binaryWordExpansion24 (B C : M24 ι) (z : ℂ) (n : ℕ) :
    ((binaryWords24 n).map fun w =>
      z ^ w.count true • binaryWordMatrix24 B C w).sum = (B + z • C)^n := by
  induction n with
  | zero => simp [binaryWords24,binaryWordMatrix24]
  | succ n ih =>
    rw [pow_succ']
    simp only [binaryWords24,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      List.count_cons,binaryWordMatrix24, Bool.false_eq_true, if_false, if_true,
      beq_self_eq_true, add_zero, pow_succ]
    rw [add_mul, ← ih]
    congr 1
    · rw [← List.sum_map_mul_left]
      simp only [Matrix.mul_smul]
      rfl
    · rw [← List.sum_map_mul_left]
      simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]

noncomputable def momentLinear24 (v : ι → ℂ) : M24 ι →ₗ[ℂ] ℂ where
  toFun A := star v ⬝ᵥ (A *ᵥ v)
  map_add' A B := by simp [Matrix.add_mulVec,dotProduct_add]
  map_smul' t A := by simp [Matrix.smul_mulVec,dotProduct_smul]

noncomputable def wordMomentPolynomial24 (B C : M24 ι) (v : ι → ℂ) (n : ℕ) : ℂ[X] :=
  ((binaryWords24 n).map fun w =>
    monomial (w.count true) (momentLinear24 v (binaryWordMatrix24 B C w))).sum

theorem wordMomentPolynomial_eval24 (B C : M24 ι) (v : ι → ℂ) (n : ℕ) (z : ℂ) :
    (wordMomentPolynomial24 B C v n).eval z =
      momentLinear24 v ((B + z • C)^n) := by
  unfold wordMomentPolynomial24
  rw [← binaryWordExpansion24]
  change (evalRingHom z) _ = _
  simp only [map_list_sum, List.map_map, Function.comp_def, coe_evalRingHom]
  congr 1
  apply List.map_congr_left
  intro w hw
  simp [Polynomial.eval_monomial, mul_comm]

theorem almostNormal_word_coefficient24 (B : M24 ι) (x y : ι → ℂ)
    (h : Bᴴ*B - B*Bᴴ = rankOne y - rankOne x) (n k : ℕ) :
    ((binaryWords24 n).map fun w =>
      if w.count true=k then momentLinear24 y (binaryWordMatrix24 B Bᴴ w) else 0).sum =
    ((binaryWords24 n).map fun w =>
      if w.count true=k then momentLinear24 x (binaryWordMatrix24 B Bᴴ w) else 0).sum := by
  have hh : wordMomentPolynomial24 B Bᴴ y n = wordMomentPolynomial24 B Bᴴ x n := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (f := fun t : ℝ => (t : ℂ))
      Complex.ofReal_injective).mono ?_
    rintro _ ⟨t,rfl⟩
    change (wordMomentPolynomial24 B Bᴴ y n).eval (t : ℂ) = _
    rw [wordMomentPolynomial_eval24,wordMomentPolynomial_eval24]
    exact almostNormal_rankOne_pencil_moment24 B x y t h n
  have hc := congrArg (fun q : ℂ[X] => q.coeff k) hh
  simpa only [wordMomentPolynomial24,Polynomial.coeff_list_sum_map,Polynomial.coeff_monomial] using hc

#print axioms almostNormal_word_coefficient24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix
open Polynomial
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem binaryWordMatrix_append24 (B C : M24 ι) (u w : List Bool) :
    binaryWordMatrix24 B C (u++w) =
      binaryWordMatrix24 B C u * binaryWordMatrix24 B C w := by
  induction u with
  | nil => simp [binaryWordMatrix24]
  | cons a u ih => simp [binaryWordMatrix24, ih, mul_assoc]

theorem binaryWordReverseExpansion24 (B C : M24 ι) (z : ℂ) (n : ℕ) :
    ((binaryWords24 n).map fun w =>
      z ^ w.count true • binaryWordMatrix24 B C w.reverse).sum = (B + z • C)^n := by
  induction n with
  | zero => simp [binaryWords24,binaryWordMatrix24]
  | succ n ih =>
    rw [pow_succ]
    simp only [binaryWords24,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      List.count_cons,List.reverse_cons,binaryWordMatrix_append24,binaryWordMatrix24,
      Bool.false_eq_true, if_false, if_true,beq_self_eq_true,mul_one,pow_succ]
    rw [mul_add, ← ih]
    congr 1
    · rw [← List.sum_map_mul_right]
      simp only [Matrix.smul_mul]
      rfl
    · rw [← List.sum_map_mul_right]
      simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      congr 1
      apply List.map_congr_left
      intro w _
      rw [mul_comm]

noncomputable def pairMomentLinear24 (u v : ι → ℂ) : M24 ι →ₗ[ℂ] ℂ where
  toFun A := star u ⬝ᵥ (A *ᵥ v)
  map_add' A B := by simp [Matrix.add_mulVec,dotProduct_add]
  map_smul' t A := by simp [Matrix.smul_mulVec,dotProduct_smul]

theorem almostNormal_word_balanced_coefficients24 (B : M24 ι) (x y : ι → ℂ)
    (h : Bᴴ*B - B*Bᴴ = rankOne y - rankOne x) (a b : Bool) (n k : ℕ) :
    let u : Bool → ι → ℂ := fun j => if j then y else x
    ((binaryWords24 n).map fun w => if w.count true=k then
      pairMomentLinear24 (u a) (u b) (binaryWordMatrix24 B Bᴴ w) else 0).sum =
    ((binaryWords24 n).map fun w => if w.count true=k then
      pairMomentLinear24 (u (!b)) (u (!a)) (binaryWordMatrix24 B Bᴴ w.reverse) else 0).sum := by
  let u : Bool → ι → ℂ := fun j => if j then y else x
  change _ = _
  let p (F : List Bool → M24 ι) (j l : Bool) : ℂ[X] :=
    ((binaryWords24 n).map fun w =>
      monomial (w.count true) (pairMomentLinear24 (u j) (u l) (F w))).sum
  let W := binaryWordMatrix24 B Bᴴ
  have hv (F : List Bool → M24 ι) (j l : Bool) (z : ℂ)
      (hF : ((binaryWords24 n).map fun w => z ^ w.count true • F w).sum =
        (B + z • Bᴴ)^n) :
      (p F j l).eval z = pairMomentLinear24 (u j) (u l) ((B + z • Bᴴ)^n) := by
    dsimp only [p]
    rw [← hF]
    change (evalRingHom z) _ = _
    simp only [map_list_sum, List.map_map, Function.comp_def, coe_evalRingHom]
    congr 1
    apply List.map_congr_left
    intro w _
    simp [Polynomial.eval_monomial, mul_comm]
  have he : p W a b = p (W ∘ List.reverse) (!b) (!a) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (f := fun t : ℝ => (t : ℂ))
      Complex.ofReal_injective).mono ?_
    rintro _ ⟨t,rfl⟩
    change (p W a b).eval (t : ℂ) = (p (W ∘ List.reverse) (!b) (!a)).eval (t : ℂ)
    rw [hv W a b _ (binaryWordExpansion24 _ _ _ _),
      hv (W ∘ List.reverse) (!b) (!a) _ (binaryWordReverseExpansion24 _ _ _ _)]
    have hd := almostNormal_rankOne_pencil_moment24 B x y t h n
    cases a <;> cases b
    · simpa [u,pairMomentLinear24] using hd.symm
    · rfl
    · rfl
    · simpa [u,pairMomentLinear24] using hd
  have hc := congrArg (fun q : ℂ[X] => q.coeff k) he
  simpa only [p,W,Function.comp_apply,Polynomial.coeff_list_sum_map,
    Polynomial.coeff_monomial] using hc

#print axioms almostNormal_word_balanced_coefficients24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pairMoment_rankOne_insert24 (u v z : ι → ℂ) (U V : M24 ι) :
    pairMomentLinear24 u v (U * rankOne z * V) =
      pairMomentLinear24 u z U * pairMomentLinear24 z v V := by
  change star u ⬝ᵥ ((U * Matrix.vecMulVec z (star z) * V) *ᵥ v) =
    (star u ⬝ᵥ (U *ᵥ z)) * (star z ⬝ᵥ (V *ᵥ v))
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,Matrix.vecMulVec_mulVec,
    Matrix.mulVec_smul,dotProduct_smul]
  simp [smul_eq_mul,mul_comm]

theorem almostNormal_adjacent_word_diff24 (B : M24 ι) (x y : ι → ℂ)
    (h : Bᴴ*B - B*Bᴴ = rankOne y - rankOne x)
    (p q : List Bool)
    (ihp : ∀ a b : Bool,
      let u : Bool → ι → ℂ := fun i => if i then y else x
      pairMomentLinear24 (u a) (u b) (binaryWordMatrix24 B Bᴴ p) =
      pairMomentLinear24 (u (!b)) (u (!a)) (binaryWordMatrix24 B Bᴴ p.reverse))
    (ihq : ∀ a b : Bool,
      let u : Bool → ι → ℂ := fun i => if i then y else x
      pairMomentLinear24 (u a) (u b) (binaryWordMatrix24 B Bᴴ q) =
      pairMomentLinear24 (u (!b)) (u (!a)) (binaryWordMatrix24 B Bᴴ q.reverse))
    (a b : Bool) :
    let u : Bool → ι → ℂ := fun i => if i then y else x
    let D (w : List Bool) :=
      pairMomentLinear24 (u a) (u b) (binaryWordMatrix24 B Bᴴ w) -
      pairMomentLinear24 (u (!b)) (u (!a)) (binaryWordMatrix24 B Bᴴ w.reverse)
    D (p ++ [true,false] ++ q) = D (p ++ [false,true] ++ q) := by
  let u : Bool → ι → ℂ := fun i => if i then y else x
  let F (i j : Bool) (w : List Bool) :=
    pairMomentLinear24 (u i) (u j) (binaryWordMatrix24 B Bᴴ w)
  change F a b _ - F (!b) (!a) _ = F a b _ - F (!b) (!a) _
  have hdiff (i j : Bool) (s t : List Bool) :
      F i j (s ++ [true,false] ++ t) - F i j (s ++ [false,true] ++ t) =
       F i true s * F true j t - F i false s * F false j t := by
    dsimp only [F]
    simp only [binaryWordMatrix_append24]
    rw [← map_sub]
    simp only [binaryWordMatrix24, Bool.false_eq_true, if_false, if_true, mul_one]
    rw [← sub_mul,← mul_sub,h,mul_sub,sub_mul,map_sub,
      pairMoment_rankOne_insert24,pairMoment_rankOne_insert24]
    rfl
  have r₁ : (p ++ [true,false] ++ q).reverse = q.reverse ++ [false,true] ++ p.reverse := by
    simp [List.reverse_append,List.append_assoc]
  have r₂ : (p ++ [false,true] ++ q).reverse = q.reverse ++ [true,false] ++ p.reverse := by
    simp [List.reverse_append,List.append_assoc]
  rw [r₁,r₂]
  have hp₀ : F a false p = F true (!a) p.reverse := ihp a false
  have hp₁ : F a true p = F false (!a) p.reverse := ihp a true
  have hq₀ : F false b q = F (!b) true q.reverse := ihq false b
  have hq₁ : F true b q = F (!b) false q.reverse := ihq true b
  linear_combination hdiff a b p q +
    hdiff (!b) (!a) q.reverse p.reverse +
    (F a true p) * hq₁ +
    (F (!b) false q.reverse) * hp₁ -
    (F a false p) * hq₀ -
    (F (!b) true q.reverse) * hp₀

#print axioms almostNormal_adjacent_word_diff24
end
end ChenDokovic

namespace ChenDokovic

theorem binaryWords_mem24 (w : List Bool) : w ∈ binaryWords24 w.length := by
  induction w with
  | nil => simp [binaryWords24]
  | cons a w ih =>
    cases a <;> simp only [List.length_cons,binaryWords24,List.mem_append] <;>
      first | exact Or.inl (List.mem_map.mpr ⟨w,ih,rfl⟩) | exact Or.inr (List.mem_map.mpr ⟨w,ih,rfl⟩)

theorem binaryWords_length24 (n : ℕ) (w : List Bool) (h : w ∈ binaryWords24 n) :
    w.length=n := by
  induction n generalizing w with
  | zero => simpa [binaryWords24] using h
  | succ n ih =>
    simp only [binaryWords24,List.mem_append,List.mem_map] at h
    rcases h with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩ <;> simp [ih _ hv]

theorem count_bool_total24 (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;> simp [List.count_cons] <;> omega

theorem wordDiff_permutation24 (D : List Bool → ℂ) (n : ℕ)
    (hs : ∀ p q : List Bool, p.length + q.length + 2 = n →
      D (p++[true,false]++q)=D (p++[false,true]++q)) {w v : List Bool}
    (hp : w.Perm v) : ∀ p : List Bool, (p++w).length=n → D (p++w)=D (p++v) := by
  induction hp with
  | nil => simp
  | cons x h ih =>
    intro p hp
    simpa [List.append_assoc] using ih (p++[x]) (by simpa [List.append_assoc] using hp)
  | swap x y w =>
    intro p hp
    have hh : p.length + w.length + 2 = n := by simp at hp; omega
    cases x <;> cases y
    · rfl
    · simpa [List.append_assoc] using hs p w hh
    · simpa [List.append_assoc] using (hs p w hh).symm
    · rfl
  | trans h₁ h₂ ih₁ ih₂ =>
    intro p hn
    exact (ih₁ p hn).trans (ih₂ p (by simpa [List.length_append,← h₁.length_eq] using hn))

theorem constantWordFiber_sum24 (D : List Bool → ℂ) (w : List Bool)
    (L : List (List Bool))
    (h : ∀ v ∈ L, v.count true=w.count true → D v=D w) :
    (L.map fun v => if v.count true=w.count true then D v else 0).sum =
      ((L.filter fun v => v.count true == w.count true).length : ℂ) * D w := by
  induction L with
  | nil => simp
  | cons v L ih =>
    have ht : ∀ z ∈ L, z.count true=w.count true → D z=D w :=
      fun z hz => h z (List.mem_cons_of_mem _ hz)
    by_cases hv : v.count true = w.count true
    · simp [hv,h v (List.mem_cons_self) hv, ih ht,add_mul,add_comm]
    · simp [hv,ih ht]

end ChenDokovic

namespace ChenDokovic
open scoped Matrix
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem almostNormal_all_word_moments24 (B : M24 ι) (x y : ι → ℂ)
    (h : Bᴴ*B - B*Bᴴ = rankOne y - rankOne x) (w : List Bool) (a b : Bool) :
    let u : Bool → ι → ℂ := fun i => if i then y else x
    pairMomentLinear24 (u a) (u b) (binaryWordMatrix24 B Bᴴ w) =
      pairMomentLinear24 (u (!b)) (u (!a)) (binaryWordMatrix24 B Bᴴ w.reverse) := by
  let u : Bool → ι → ℂ := fun i => if i then y else x
  let F (a b : Bool) (w : List Bool) :=
    pairMomentLinear24 (u a) (u b) (binaryWordMatrix24 B Bᴴ w)
  suffices ∀ n (w : List Bool), w.length = n → ∀ a b,
      F a b w = F (!b) (!a) w.reverse from this _ w rfl a b
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hw a b
    let D (v : List Bool) := F a b v - F (!b) (!a) v.reverse
    have hinv (v : List Bool) (hv : v ∈ binaryWords24 n)
        (hc : v.count true=w.count true) : D v=D w := by
      have hl := binaryWords_length24 n v hv
      have hp : v.Perm w := by
        apply List.perm_iff_count.mpr
        intro z
        cases z
        · have hv' := count_bool_total24 v
          have hw' := count_bool_total24 w
          omega
        · exact hc
      have hs (p q : List Bool) (hh : p.length + q.length + 2 = n) :
          D (p++[true,false]++q)=D (p++[false,true]++q) :=
        almostNormal_adjacent_word_diff24 B x y h p q
          (ih _ (by omega) p rfl) (ih _ (by omega) q rfl) a b
      simpa using wordDiff_permutation24 D n hs hp [] (by simpa using hl)
    have hsum := constantWordFiber_sum24 D w (binaryWords24 n) hinv
    have hz : ((binaryWords24 n).map fun v => if v.count true=w.count true then D v else 0).sum = 0 := by
      have hb := almostNormal_word_balanced_coefficients24 B x y h a b n (w.count true)
      change ((binaryWords24 n).map (fun v => if v.count true=w.count true then F a b v else 0)).sum =
        ((binaryWords24 n).map (fun v => if v.count true=w.count true then F (!b) (!a) v.reverse else 0)).sum at hb
      have hmap (v : List Bool) :
          (if v.count true=w.count true then D v else 0) =
            (if v.count true=w.count true then F a b v else 0) -
            (if v.count true=w.count true then F (!b) (!a) v.reverse else 0) := by
        split <;> simp_all [D]
      simp_rw [hmap]
      rw [show ∀ (L : List (List Bool)) (f g : List Bool → ℂ),
        (L.map fun v => f v-g v).sum = (L.map f).sum-(L.map g).sum from by
          intro L f g; induction L with
          | nil => simp
          | cons v L ih => simp only [List.map_cons,List.sum_cons,ih]; abel, hb, sub_self]
    have hmem : w ∈ (binaryWords24 n).filter (fun v => v.count true == w.count true) := by
      simp [← hw,binaryWords_mem24]
    have hpos : 0 < ((binaryWords24 n).filter (fun v => v.count true == w.count true)).length :=
      List.length_pos_of_mem hmem
    have hne : (((binaryWords24 n).filter (fun v => v.count true == w.count true)).length : ℂ) ≠ 0 := by
      exact_mod_cast hpos.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hsum.symm.trans hz)).resolve_left hne)

#print axioms almostNormal_all_word_moments24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem binaryWordMatrix_adjoint24 (B : M24 ι) (w : List Bool) :
    (binaryWordMatrix24 B Bᴴ w)ᴴ = binaryWordMatrix24 B Bᴴ (w.reverse.map not) := by
  induction w with
  | nil => simp [binaryWordMatrix24]
  | cons b w ih =>
    rw [binaryWordMatrix24,Matrix.conjTranspose_mul,ih,List.reverse_cons,List.map_append,
      binaryWordMatrix_append24]
    cases b <;> simp [binaryWordMatrix24]

theorem pairMoment_word_gram24 (B : M24 ι) (a b : ι → ℂ) (w v : List Bool) :
    pairMomentLinear24 a b (binaryWordMatrix24 B Bᴴ (w.reverse.map not ++ v)) =
      star (binaryWordMatrix24 B Bᴴ w *ᵥ a) ⬝ᵥ (binaryWordMatrix24 B Bᴴ v *ᵥ b) := by
  rw [binaryWordMatrix_append24, ← binaryWordMatrix_adjoint24]
  simp only [pairMomentLinear24,LinearMap.coe_mk,AddHom.coe_mk]
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.dotProduct_mulVec,Matrix.star_mulVec]

theorem almostNormal_reversed_word_gram24 (B : M24 ι) (x y : ι → ℂ)
    (h : Bᴴ*B - B*Bᴴ = rankOne y - rankOne x)
    (w v : List Bool) (a b : Bool) :
    let u : Bool → ι → ℂ := fun i => if i then y else x
    star (binaryWordMatrix24 B Bᴴ w *ᵥ u a) ⬝ᵥ (binaryWordMatrix24 B Bᴴ v *ᵥ u b) =
    star (binaryWordMatrix24 B Bᴴ (v.map not) *ᵥ u (!b)) ⬝ᵥ
      (binaryWordMatrix24 B Bᴴ (w.map not) *ᵥ u (!a)) := by
  let u : Bool → ι → ℂ := fun i => if i then y else x
  change _ = _
  rw [← pairMoment_word_gram24, ← pairMoment_word_gram24]
  have hh := almostNormal_all_word_moments24 B x y h (w.reverse.map not ++ v) a b
  simpa [List.reverse_append,List.map_reverse,List.reverse_reverse, List.map_map,Function.comp_def]
    using hh

#print axioms almostNormal_reversed_word_gram24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix ComplexOrder
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def almostNormalAtom24 (B : M24 ι) (x y : ι → ℂ)
    (w : List Bool) (a : Bool) : ι → ℂ :=
  binaryWordMatrix24 B Bᴴ w *ᵥ (if a then y else x)

noncomputable def almostNormalPairSpan24 (B : M24 ι) (x y : ι → ℂ) :
    Submodule ℂ ((ι → ℂ) × (ι → ℂ)) :=
  Submodule.span ℂ (Set.range fun q : List Bool × Bool =>
    (almostNormalAtom24 B x y q.1 q.2, star (almostNormalAtom24 B x y (q.1.map not) (!q.2))))

theorem almostNormalPairSpan_gram24 (B : M24 ι) (x y : ι → ℂ)
    (h : Bᴴ*B - B*Bᴴ = rankOne y - rankOne x)
    {p q : (ι → ℂ) × (ι → ℂ)}
    (hp : p ∈ almostNormalPairSpan24 B x y) (hq : q ∈ almostNormalPairSpan24 B x y) :
    star p.1 ⬝ᵥ q.1 = star p.2 ⬝ᵥ q.2 := by
  apply Submodule.span_induction₂ (p := fun a b _ _ =>
    star a.1 ⬝ᵥ b.1 = star a.2 ⬝ᵥ b.2) _ _ _ _ _ _ _ hp hq
  · rintro _ _ ⟨⟨w,a⟩,rfl⟩ ⟨⟨v,b⟩,rfl⟩
    simpa [almostNormalAtom24, dotProduct_comm] using
      almostNormal_reversed_word_gram24 B x y h w v a b
  · intros
    simp
  · intros
    simp
  · intro a b c ha hb hc h₁ h₂
    simp only [Prod.fst_add,Prod.snd_add,star_add,add_dotProduct,h₁,h₂]
  · intro a b c ha hb hc h₁ h₂
    simp only [Prod.fst_add,Prod.snd_add,dotProduct_add,h₁,h₂]
  · intro r a b ha hb he
    simp only [Prod.smul_fst,Prod.smul_snd,star_smul,smul_dotProduct,he]
  · intro r a b ha hb he
    simp only [Prod.smul_fst,Prod.smul_snd,dotProduct_smul,he]

theorem almostNormalPairSpan_singleValued24 (B : M24 ι) (x y : ι → ℂ)
    (h : Bᴴ*B - B*Bᴴ = rankOne y - rankOne x)
    {p q : (ι → ℂ) × (ι → ℂ)}
    (hp : p ∈ almostNormalPairSpan24 B x y) (hq : q ∈ almostNormalPairSpan24 B x y)
    (hf : p.1 = q.1) : p.2=q.2 := by
  have hs := almostNormalPairSpan_gram24 B x y h
    ((almostNormalPairSpan24 B x y).sub_mem hp hq)
    ((almostNormalPairSpan24 B x y).sub_mem hp hq)
  change star (p.1-q.1) ⬝ᵥ (p.1-q.1) = star (p.2-q.2) ⬝ᵥ (p.2-q.2) at hs
  rw [hf,sub_self,star_zero,zero_dotProduct] at hs
  exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hs.symm)

theorem almostNormalPairSpan_swap24 (B : M24 ι) (x y : ι → ℂ)
    {p : (ι → ℂ) × (ι → ℂ)}
    (hp : p ∈ almostNormalPairSpan24 B x y) :
    (star p.2,star p.1) ∈ almostNormalPairSpan24 B x y := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨⟨w,a⟩,rfl⟩ := hp
    apply Submodule.subset_span
    refine ⟨(w.map not,!a),?_⟩
    simp [List.map_map,Function.comp_def]
  | zero =>
    rw [show (star ((0 : (ι → ℂ) × (ι → ℂ)).2),star ((0 : (ι → ℂ) × (ι → ℂ)).1)) =
        0 by ext <;> simp]
    exact (almostNormalPairSpan24 B x y).zero_mem
  | add p q hp hq hip hiq =>
    have hc := (almostNormalPairSpan24 B x y).add_mem hip hiq
    simpa [star_add] using hc
  | smul z p hp hip =>
    have hc := (almostNormalPairSpan24 B x y).smul_mem (star z) hip
    simpa [star_smul] using hc

def almostNormalCyclic24 (B : M24 ι) (x y : ι → ℂ) : Set (ι → ℂ) :=
  {p | ∃ q, (p,star q) ∈ almostNormalPairSpan24 B x y}

theorem almostNormalCyclic_involutionGraph24 (B : M24 ι) (x y : ι → ℂ)
    (h : Bᴴ*B - B*Bᴴ = rankOne y - rankOne x)
    (p : ι → ℂ) (hp : p ∈ almostNormalCyclic24 B x y) :
    ∃! q : ι → ℂ, (p,star q) ∈ almostNormalPairSpan24 B x y ∧
                   (q,star p) ∈ almostNormalPairSpan24 B x y := by
  obtain ⟨q,hq⟩ := hp
  refine ⟨q,⟨hq,?_⟩,?_⟩
  · simpa using almostNormalPairSpan_swap24 B x y hq
  · intro r hr
    have hs := almostNormalPairSpan_singleValued24 B x y h hr.1 hq rfl
    exact star_injective hs

#print axioms almostNormalCyclic_involutionGraph24
#print axioms almostNormalPairSpan_singleValued24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix ComplexOrder
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem almostNormalPairSpan_intertwines24 (B : M24 ι) (x y : ι → ℂ)
    (b : Bool) {p : (ι → ℂ) × (ι → ℂ)} (hp : p ∈ almostNormalPairSpan24 B x y) :
    let D := if b then Bᴴ else B
    (D *ᵥ p.1,Dᵀ *ᵥ p.2) ∈ almostNormalPairSpan24 B x y := by
  let D := if b then Bᴴ else B
  change (D *ᵥ p.1,Dᵀ *ᵥ p.2) ∈ _
  have hD : Dᴴ = if !b then Bᴴ else B := by cases b <;> simp [D]
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨⟨w,a⟩,rfl⟩ := hp
    apply Submodule.subset_span
    refine ⟨(b::w,a), Prod.ext ?_ ?_⟩
    · simp [almostNormalAtom24,binaryWordMatrix24,D,Matrix.mulVec_mulVec]
    · simp only [List.map_cons,almostNormalAtom24,binaryWordMatrix24]
      rw [← hD, ← Matrix.mulVec_mulVec, Matrix.star_mulVec,
        Matrix.conjTranspose_conjTranspose,Matrix.mulVec_transpose]
  | zero =>
    rw [show (D *ᵥ ((0 : (ι → ℂ) × (ι → ℂ)).1),Dᵀ *ᵥ ((0 : (ι → ℂ) × (ι → ℂ)).2)) = 0 by ext <;> simp]
    exact (almostNormalPairSpan24 B x y).zero_mem
  | add p q hp hq hip hiq =>
    simpa [Matrix.mulVec_add] using (almostNormalPairSpan24 B x y).add_mem hip hiq
  | smul z p hp hip =>
    simpa [Matrix.mulVec_smul] using (almostNormalPairSpan24 B x y).smul_mem z hip

theorem almostNormalCyclic_graph_intertwines24 (B : M24 ι) (x y : ι → ℂ)
    (b : Bool) {p q : ι → ℂ}
    (hp : (p,star q) ∈ almostNormalPairSpan24 B x y) :
    let D := if b then Bᴴ else B
    (D *ᵥ p,star (Dᴴ *ᵥ q)) ∈ almostNormalPairSpan24 B x y := by
  let D := if b then Bᴴ else B
  have hh := almostNormalPairSpan_intertwines24 B x y b hp
  change (D *ᵥ p,Dᵀ *ᵥ star q) ∈ almostNormalPairSpan24 B x y at hh
  change (D *ᵥ p,star (Dᴴ *ᵥ q)) ∈ _
  rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,← Matrix.mulVec_transpose]
  exact hh

#print axioms almostNormalCyclic_graph_intertwines24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix ComplexOrder
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem almostNormal_flip_dependence24 (B : M24 ι) (x y : ι → ℂ)
    (h : Bᴴ*B - B*Bᴴ = rankOne y - rankOne x)
    {a b c d : ℂ}
    (hd : a • (Bᴴ *ᵥ y) + b • y = c • (B *ᵥ x) + d • x) :
    star a • (B *ᵥ x) + star b • x =
      star c • (Bᴴ *ᵥ y) + star d • y := by
  let G := almostNormalPairSpan24 B x y
  have hx : (x,star y) ∈ G := by
    apply Submodule.subset_span
    refine ⟨([],false),?_⟩
    simp [almostNormalAtom24,binaryWordMatrix24]
  have hy : (y,star x) ∈ G := by
    simpa using almostNormalPairSpan_swap24 B x y hx
  have h₁ : (Bᴴ *ᵥ y,star (B *ᵥ x)) ∈ G := by
    simpa using almostNormalCyclic_graph_intertwines24 B x y true hy
  have h₂ : (B *ᵥ x,star (Bᴴ *ᵥ y)) ∈ G := by
    simpa using almostNormalCyclic_graph_intertwines24 B x y false hx
  have hl := G.add_mem (G.smul_mem a h₁) (G.smul_mem b hy)
  have hr := G.add_mem (G.smul_mem c h₂) (G.smul_mem d hx)
  have hs := almostNormalPairSpan_singleValued24 B x y h hl hr hd
  have hs' := congrArg star hs
  simpa [star_add,star_smul] using hs'

theorem almostNormal_augmented_pencil_root24
    (B : M24 ι) (x y : ι → ℂ) (τ : ℂ) (hy : y ≠ 0) :
    ∃ (t s : ℂ) (z : ι → ℂ), z ≠ 0 ∧
      (B *ᵥ z - t • z) + s • y = 0 ∧
      star x ⬝ᵥ z + (τ-t)*s = 0 := by
  let A : Module.End ℂ ((ι → ℂ) × ℂ) := {
    toFun := fun p => (B *ᵥ p.1 + p.2 • y,star x ⬝ᵥ p.1 + τ*p.2)
    map_add' := by
      intro p q
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add,Prod.snd_add,Matrix.mulVec_add,add_smul]
        abel
      · simp only [Prod.fst_add,Prod.snd_add,dotProduct_add,mul_add]
        abel
    map_smul' := by
      intro a p
      refine Prod.ext ?_ ?_
      · simp [Matrix.mulVec_smul,smul_add,smul_smul]
      · simp [dotProduct_smul,smul_eq_mul]; ring }
  obtain ⟨t,ht⟩ := A.exists_eigenvalue
  obtain ⟨⟨z,s⟩,he,hne⟩ := ht.exists_hasEigenvector
  have heq := Module.End.mem_eigenspace_iff.mp he
  change (B *ᵥ z + s • y,star x ⬝ᵥ z + τ*s) = (t • z,t*s) at heq
  have h₁ := congrArg Prod.fst heq
  have h₂ := congrArg Prod.snd heq
  change B *ᵥ z + s • y = t • z at h₁
  change star x ⬝ᵥ z + τ*s = t*s at h₂
  refine ⟨t,s,z,?_,?_,?_⟩
  · intro hz
    have hs : s • y=0 := by simpa [hz] using h₁
    have hs0 := (smul_eq_zero.mp hs).resolve_right hy
    exact hne (by simp [hz,hs0])
  · rw [sub_add_eq_add_sub,h₁,sub_self]
  · rw [sub_mul,← add_sub_assoc,h₂,sub_self]

#print axioms almostNormal_augmented_pencil_root24
#print axioms almostNormal_flip_dependence24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix ComplexOrder
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def almostNormalAugmented24 (B : M24 ι) (x y : ι → ℂ) (τ : ℂ) :
    M24 (ι ⊕ Unit) :=
  Matrix.fromBlocks B (fun i _ => y i) (fun _ j => star (x j)) (fun _ _ => τ)

theorem almostNormalAugmented_adjoint24 (B : M24 ι) (x y : ι → ℂ) (τ : ℂ) :
    (almostNormalAugmented24 B x y τ)ᴴ = almostNormalAugmented24 Bᴴ y x (star τ) := by
  ext i j
  cases i <;> cases j <;> simp [almostNormalAugmented24,Matrix.conjTranspose_apply]

theorem almostNormalAugmented_normal24 (B : M24 ι) (x y : ι → ℂ) (τ : ℂ)
    (h : Bᴴ*B - B*Bᴴ = rankOne y - rankOne x)
    (hτ : B *ᵥ x - τ • x = Bᴴ *ᵥ y - star τ • y) :
    let A := almostNormalAugmented24 B x y τ
    Aᴴ*A = A*Aᴴ := by
  dsimp only
  rw [almostNormalAugmented_adjoint24]
  simp only [almostNormalAugmented24,Matrix.fromBlocks_multiply]
  have ha : Bᴴ*B + rankOne x = B*Bᴴ + rankOne y := by
    calc
      _ = (Bᴴ*B - B*Bᴴ) + B*Bᴴ + rankOne x := by abel
      _ = _ := by rw [h]; abel
  have hb : Bᴴ *ᵥ y + τ • x = B *ᵥ x + star τ • y := by
    calc
      _ = (Bᴴ *ᵥ y - star τ • y) + star τ • y + τ • x := by abel
      _ = _ := by rw [← hτ]; abel
  have hc : star y ⬝ᵥ y = star x ⬝ᵥ x := by
    have ht := congrArg Matrix.trace h
    have hm (v : ι → ℂ) : Matrix.trace (rankOne v) = star v ⬝ᵥ v := by
      change Matrix.trace (Matrix.vecMulVec v (star v)) = _
      rw [Matrix.trace_vecMulVec,dotProduct_comm]
    rw [Matrix.trace_sub,Matrix.trace_mul_comm Bᴴ B,sub_self,Matrix.trace_sub,hm,hm] at ht
    exact sub_eq_zero.mp ht.symm
  ext i j
  rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
  · simpa [Matrix.fromBlocks,Matrix.mul_apply,rankOne] using
      congrArg (fun M : M24 ι => M i j) ha
  · simpa [Matrix.fromBlocks,Matrix.mul_apply,Matrix.mulVec,dotProduct,smul_eq_mul,mul_comm]
      using congrFun hb i
  · have hz := congrArg star (congrFun hb j)
    simp only [Pi.add_apply,Pi.smul_apply,star_add,smul_eq_mul,star_mul,star_star] at hz
    have hz' : (star y ᵥ* B) j + star τ * star (x j) =
        (star x ᵥ* Bᴴ) j + τ * star (y j) := by
      change (star (Bᴴ *ᵥ y)) j + star (x j) * star τ = (star (B *ᵥ x)) j + star (y j) * τ at hz
      simp only [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose] at hz
      simpa only [
        mul_comm (star (x j)) (star τ),mul_comm (star (y j)) τ] using hz
    simpa [Matrix.fromBlocks,Matrix.mul_apply,Matrix.vecMul,dotProduct] using hz'
  · have hh : (star y ⬝ᵥ y) + star τ*τ = (star x ⬝ᵥ x) + τ*star τ := by
      rw [hc,mul_comm (star τ) τ]
    simpa [Matrix.fromBlocks,Matrix.mul_apply,dotProduct] using hh

#print axioms almostNormalAugmented_normal24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix ComplexOrder
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem normalMatrix_conjugateEigenvector24 (A : M24 ι) (t : ℂ) (v : ι → ℂ)
    (hn : Aᴴ*A = A*Aᴴ) (he : A *ᵥ v = t • v) : Aᴴ *ᵥ v = star t • v := by
  let C := A - t • 1
  have hc : Cᴴ = Aᴴ - star t • 1 := by simp [C]
  have hm : C*Cᴴ = Cᴴ*C := by
    rw [hc]
    dsimp [C]
    simp only [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul,smul_smul,hn]
    rw [mul_comm t ((starRingEnd ℂ) t)]
    abel
  have hz : C *ᵥ v = 0 := by simp [C,Matrix.sub_mulVec,Matrix.smul_mulVec,he]
  have hv : (C * Cᴴ) *ᵥ v = 0 := by
    rw [hm,← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero]
  have hv' := (Matrix.self_mul_conjTranspose_mulVec_eq_zero C v).mp hv
  rw [hc,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at hv'
  exact sub_eq_zero.mp hv'

theorem almostNormalAugmented_paired_pencil24 (B : M24 ι) (x y : ι → ℂ) (τ : ℂ)
    (h : Bᴴ*B - B*Bᴴ = rankOne y - rankOne x)
    (hτ : B *ᵥ x - τ • x = Bᴴ *ᵥ y - star τ • y)
    (hy : y ≠ 0) :
    ∃ (t s : ℂ) (z : ι → ℂ), z ≠ 0 ∧
      (B *ᵥ z - t • z) + s • y = 0 ∧
      (Bᴴ *ᵥ z - star t • z) + s • x = 0 := by
  obtain ⟨t,s,z,hz,h₁,h₂⟩ := almostNormal_augmented_pencil_root24 B x y τ hy
  let v := Sum.elim z (fun _ : Unit => s)
  have heq (T : M24 ι) (p q : ι → ℂ) (a : ℂ) :
      almostNormalAugmented24 T p q a *ᵥ v =
        Sum.elim (T *ᵥ z + s • q) (fun _ : Unit => star p ⬝ᵥ z + a*s) := by
    ext i
    cases i <;> simp [almostNormalAugmented24,Matrix.fromBlocks_mulVec,v,
      Matrix.mulVec,dotProduct,smul_eq_mul,mul_comm]
  have he : almostNormalAugmented24 B x y τ *ᵥ v = t • v := by
    rw [heq]
    ext i
    cases i
    · have hf : B *ᵥ z + s • y = t • z :=
        sub_eq_zero.mp (by simpa [sub_add_eq_add_sub] using h₁)
      exact congrFun hf _
    · change star x ⬝ᵥ z + τ*s = t*s
      exact sub_eq_zero.mp (by simpa [sub_mul,add_sub_assoc] using h₂)
  have he' := normalMatrix_conjugateEigenvector24 _ t v
    (almostNormalAugmented_normal24 B x y τ h hτ) he
  rw [almostNormalAugmented_adjoint24,heq] at he'
  refine ⟨t,s,z,hz,h₁,?_⟩
  rw [sub_add_eq_add_sub]
  apply sub_eq_zero.mpr
  funext i
  exact congrFun he' (Sum.inl i)

#print axioms almostNormalAugmented_paired_pencil24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem almostNormal_symmetric_dependence24 (B : M24 ι) (x y : ι → ℂ)
    (h : Bᴴ*B - B*Bᴴ = rankOne y - rankOne x)
    {a b c d : ℂ} (hne : a ≠ 0 ∨ c ≠ 0)
    (hd : a • (Bᴴ *ᵥ y) + b • y = c • (B *ᵥ x) + d • x) :
    ∃ (A D : ℂ), A ≠ 0 ∧ A • (Bᴴ *ᵥ y) + D • y =
      star A • (B *ᵥ x) + star D • x := by
  have hf := almostNormal_flip_dependence24 B x y h hd
  have hs (θ : ℂ) :
      (θ*a + star θ*star c) • (Bᴴ *ᵥ y) + (θ*b + star θ*star d) • y =
        star (θ*a + star θ*star c) • (B *ᵥ x) +
        star (θ*b + star θ*star d) • x := by
    ext i
    have hdi := congrFun hd i
    have hfi := congrFun hf i
    simp only [Pi.add_apply,Pi.smul_apply, smul_eq_mul,star_add, star_mul,star_star] at *
    linear_combination θ*hdi - star θ*hfi
  by_cases hh : a + star c = 0
  · have hx : a ≠ 0 := by
      intro ha
      have hc' : star c = 0 := by simpa [ha] using hh
      have hc : c = 0 := star_eq_zero.mp hc'
      exact hne.elim (fun hz => hz ha) (fun hz => hz hc)
    refine ⟨Complex.I*a + star Complex.I*star c,Complex.I*b + star Complex.I*star d,?_,hs Complex.I⟩
    rw [show star Complex.I = -Complex.I by simp [Complex.star_def]]
    rw [show star c = -a from eq_neg_of_add_eq_zero_right hh]
    have he : Complex.I * a + -Complex.I * -a = 2 * Complex.I * a := by ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hx
  · exact ⟨a+star c,b+star d,hh,by simpa using hs 1⟩

#print axioms almostNormal_symmetric_dependence24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix

theorem almostNormal_three_dim_symmetric24 {n : ℕ} (hn : n < 4) (hnp : 0 < n) (B : M24 (Fin n)) (x y : Fin n → ℂ)
    (h : Bᴴ*B - B*Bᴴ = rankOne y - rankOne x)
    (hli : LinearIndependent ℂ (![y,x] : Fin 2 → Fin n → ℂ)) :
    ∃ (A D : ℂ), A ≠ 0 ∧ A • (Bᴴ *ᵥ y) + D • y =
      star A • (B *ᵥ x) + star D • x := by
  let W : Fin 4 → Fin n → ℂ := ![Bᴴ *ᵥ y,y,B *ᵥ x,x]
  have hdep : ¬LinearIndependent ℂ W := by
    intro H
    have K := H.fintype_card_le_finrank
    simp [Module.finrank_fintype_fun_eq_card] at K
    omega
  obtain ⟨g,hg,⟨i,hi⟩⟩ := Fintype.not_linearIndependent_iff.mp hdep
  rw [Fin.sum_univ_four] at hg
  have hsum : g 0 • (Bᴴ *ᵥ y) + g 1 • y + g 2 • (B *ᵥ x) + g 3 • x = 0 := by
    simpa [W,add_assoc] using hg
  have hnz : g 0 ≠ 0 ∨ -g 2 ≠ 0 := by
    by_contra! H
    have hz₂ : g 2=0 := neg_eq_zero.mp H.2
    have hlin : ∑ j : Fin 2, (![g 1,g 3] : Fin 2 → ℂ) j •
        (![y,x] : Fin 2 → Fin n → ℂ) j = 0 := by
      simpa [Fin.sum_univ_two,H.1,hz₂] using hsum
    have hz := Fintype.linearIndependent_iff.mp hli _ hlin
    fin_cases i
    · exact hi H.1
    · exact hi (hz 0)
    · exact hi hz₂
    · exact hi (hz 1)
  refine almostNormal_symmetric_dependence24 B x y h (b := g 1) (d := -g 3) hnz ?_
  simp only [neg_smul]
  calc
    _ = (g 0 • (Bᴴ *ᵥ y) + g 1 • y + g 2 • (B *ᵥ x) + g 3 • x) -
          g 2 • (B *ᵥ x) - g 3 • x := by abel
    _ = _ := by rw [hsum]; abel

#print axioms almostNormal_three_dim_symmetric24
end ChenDokovic

namespace ChenDokovic
open scoped Matrix
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rankOne_unit_smul24 (x : ι → ℂ) (p : ℂ) (hp : p * star p = 1) :
    rankOne (p • x) = rankOne x := by
  ext i j
  change (p*x i) * star (p*x j) = x i * star (x j)
  rw [star_mul]
  calc
    _ = (p * star p) * (x i * star (x j)) := by ring
    _ = _ := by rw [hp,one_mul]

theorem almostNormal_symmetric_to_normalized24 (B : M24 ι) (x y : ι → ℂ)
    {A D : ℂ} (ha : A ≠ 0)
    (hs : A • (Bᴴ *ᵥ y) + D • y = star A • (B *ᵥ x) + star D • x) :
    ∃ (p τ : ℂ), p * star p = 1 ∧
      B *ᵥ (p • x) - τ • (p • x) = Bᴴ *ᵥ y - star τ • y := by
  let p := star A / A
  let τ := -star (D/A)
  refine ⟨p,τ,?_,?_⟩
  · have hstar : star p = A / star A := by
      change star (star A / A) = _
      rw [star_div₀,star_star]
    rw [hstar]
    dsimp only [p]
    field_simp [ha, show star A ≠ 0 by simpa using ha]
  · have ht : τ = -(star D / star A) := by
      change -star (D / A) = _
      rw [star_div₀]
    have ht' : star τ = -(D/A) := by
      change star (-star (D/A)) = _
      rw [star_neg,star_star]
    have hm : (-(star D / star A)) * p = -(star D/A) := by
      dsimp only [p]
      field_simp [ha,show star A ≠ 0 by simpa using ha]
    funext i
    have hi := congrFun hs i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hi
    simp only [Matrix.mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [ht',ht]
    rw [← mul_assoc,hm]
    dsimp only [p]
    field_simp [ha]
    linear_combination -hi

theorem almostNormal_independent_defect_paired_pencil24 {n : ℕ} (hn : n < 4) (hnp : 0 < n)
    (B : M24 (Fin n)) (x y : Fin n → ℂ)
    (h : Bᴴ*B - B*Bᴴ = rankOne y - rankOne x)
    (hli : LinearIndependent ℂ (![y,x] : Fin 2 → Fin n → ℂ)) :
    ∃ (t s r : ℂ) (z : Fin n → ℂ), z ≠ 0 ∧
      B *ᵥ z - t • z = s • y ∧
      Bᴴ *ᵥ z - star t • z = r • x := by
  obtain ⟨A,D,ha,hs⟩ := almostNormal_three_dim_symmetric24 hn hnp B x y h hli
  obtain ⟨p,τ,hp,hτ⟩ := almostNormal_symmetric_to_normalized24 B x y ha hs
  have hy : y ≠ 0 := hli.ne_zero 0
  have h' : Bᴴ*B - B*Bᴴ = rankOne y - rankOne (p • x) := by
    rw [rankOne_unit_smul24 x p hp]
    exact h
  obtain ⟨t,s,z,hz,h₁,h₂⟩ := almostNormalAugmented_paired_pencil24 B (p • x) y τ h' hτ hy
  refine ⟨t,-s,(-s)*p,z,hz,?_,?_⟩
  · simpa only [neg_smul] using eq_neg_of_add_eq_zero_left h₁
  · simpa only [smul_smul,neg_mul,neg_smul] using eq_neg_of_add_eq_zero_left h₂

#print axioms almostNormal_independent_defect_paired_pencil24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix ComplexOrder
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rankOne_hits_ray24 (x : ι → ℂ) (hx : x ≠ 0) (r : ℂ) :
    ∃ v : ι → ℂ, rankOne x *ᵥ v = r • x := by
  let c := star x ⬝ᵥ x
  have hc : c ≠ 0 := fun ha => hx (dotProduct_star_self_eq_zero.mp ha)
  refine ⟨(r/c) • x,?_⟩
  change Matrix.vecMulVec x (star x) *ᵥ ((r/c) • x) = r • x
  rw [Matrix.vecMulVec_mulVec,dotProduct_smul,op_smul_eq_smul]
  change ((r/c)*c) • x = r • x
  rw [div_mul_cancel₀ _ hc]

theorem Schur_rankOne_block_range24 (B C : M24 ι) (x z : ι → ℂ)
    (hx : x ≠ 0) (hd : C-Bᴴ*B = rankOne x) (t r : ℂ)
    (hz : Bᴴ *ᵥ z - t • z = r • x) :
    ∃ w : ι ⊕ ι → ℂ,
      Matrix.fromBlocks (1 : M24 ι) B Bᴴ C *ᵥ w = Sum.elim z (t • z) := by
  obtain ⟨v,hv⟩ := rankOne_hits_ray24 x hx (-r)
  let u := z - B *ᵥ v
  refine ⟨Sum.elim u v,?_⟩
  have hv' : (C-Bᴴ*B) *ᵥ v = (-r) • x := by rwa [hd]
  rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec] at hv'
  ext i
  cases i
  · simp [Matrix.fromBlocks_mulVec,u,Function.comp_def]
  · have hk : Bᴴ *ᵥ u + C *ᵥ v = t • z := by
      rw [show u = z - B *ᵥ v by rfl,Matrix.mulVec_sub]
      rw [show Bᴴ *ᵥ z - Bᴴ *ᵥ (B *ᵥ v) + C *ᵥ v =
        Bᴴ *ᵥ z + (C *ᵥ v - Bᴴ *ᵥ (B *ᵥ v)) by abel, hv',neg_smul,← hz]
      abel
    simpa [Matrix.fromBlocks_mulVec,Function.comp_def] using congrFun hk _

theorem Schur_independent_defect_actual_range24 {n : ℕ} (hn : n < 4) (hnp : 0 < n)
    (B C : M24 (Fin n)) (x y : Fin n → ℂ)
    (hd₁ : C-Bᴴ*B = rankOne x) (hd₂ : C-B*Bᴴ = rankOne y)
    (hli : LinearIndependent ℂ (![y,x] : Fin 2 → Fin n → ℂ)) :
    ∃ (t : ℂ) (z : Fin n → ℂ), z ≠ 0 ∧
      (∃ u, Matrix.fromBlocks (1 : M24 (Fin n)) B Bᴴ C *ᵥ u = Sum.elim z (star t • z)) ∧
      (∃ v, Matrix.fromBlocks (1 : M24 (Fin n)) Bᴴ B C *ᵥ v = Sum.elim z (t • z)) := by
  have h : Bᴴ*B - B*Bᴴ = rankOne y - rankOne x := by
    rw [← hd₁,← hd₂]; abel
  obtain ⟨t,s,r,z,hz,h₁,h₂⟩ := almostNormal_independent_defect_paired_pencil24 hn hnp B x y h hli
  refine ⟨t,z,hz,Schur_rankOne_block_range24 B C x z (hli.ne_zero 1) hd₁ (star t) r h₂,?_⟩
  have hh : C-(Bᴴ)ᴴ*Bᴴ = rankOne y := by simpa using hd₂
  obtain ⟨w,hw⟩ := Schur_rankOne_block_range24 Bᴴ C y z (hli.ne_zero 0) hh t s (by simpa using h₁)
  exact ⟨w,by simpa using hw⟩

#print axioms Schur_independent_defect_actual_range24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix ComplexOrder
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem normal_of_dependent_rankOne_defects24 (B : M24 ι) (x y : ι → ℂ)
    (hy : y ≠ 0) (hn : ¬LinearIndependent ℂ (![y,x] : Fin 2 → ι → ℂ))
    (h : Bᴴ*B - B*Bᴴ = rankOne y - rankOne x) : Bᴴ*B = B*Bᴴ := by
  obtain ⟨g,hg,⟨i,hi⟩⟩ := Fintype.not_linearIndependent_iff.mp hn
  have hg' : g 0 • y + g 1 • x = 0 := by simpa [Fin.sum_univ_two] using hg
  have hg₁ : g 1 ≠ 0 := by
    intro he
    have h0 : g 0 • y = 0 := by simpa [he] using hg'
    have g0 := (smul_eq_zero.mp h0).resolve_right hy
    fin_cases i
    · exact hi g0
    · exact hi he
  let lam : ℂ := -(g 0/g 1)
  have hx : x = lam • y := by
    have ha : g 1 • x = -(g 0 • y) := eq_neg_of_add_eq_zero_right hg'
    have hh := congrArg (fun a : ι → ℂ => (g 1)⁻¹ • a) ha
    simpa [smul_smul,smul_neg,inv_mul_cancel₀ hg₁,lam,div_eq_mul_inv,mul_comm,neg_smul] using hh
  have hr : rankOne x = (lam*star lam) • rankOne y := by
    rw [hx]
    ext i j
    change (lam*y i) * star (lam*y j) = (lam*star lam) * (y i * star (y j))
    rw [star_mul]
    ring
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_sub,Matrix.trace_mul_comm Bᴴ B,sub_self,
    Matrix.trace_sub,hr,Matrix.trace_smul,smul_eq_mul] at ht
  have hnn : Matrix.trace (rankOne y) ≠ 0 := by
    change Matrix.trace (Matrix.vecMulVec y (star y)) ≠ 0
    rw [Matrix.trace_vecMulVec,dotProduct_comm]
    exact fun ha => hy (dotProduct_star_self_eq_zero.mp ha)
  have hcoef : lam * star lam = 1 := (mul_right_cancel₀ hnn (by simpa using (sub_eq_zero.mp ht.symm).symm))
  rw [hr,hcoef,one_smul,sub_self] at h
  exact sub_eq_zero.mp h

theorem Schur_rankOne_defect_actual_range24 {n : ℕ} (hn : n < 4) (hnp : 0 < n)
    (B C : M24 (Fin n)) (x y : Fin n → ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hd₁ : C-Bᴴ*B = rankOne x) (hd₂ : C-B*Bᴴ = rankOne y) :
    ∃ (t : ℂ) (z : Fin n → ℂ), z ≠ 0 ∧
      (∃ u, Matrix.fromBlocks (1 : M24 (Fin n)) B Bᴴ C *ᵥ u = Sum.elim z (star t • z)) ∧
      (∃ v, Matrix.fromBlocks (1 : M24 (Fin n)) Bᴴ B C *ᵥ v = Sum.elim z (t • z)) := by
  by_cases hi : LinearIndependent ℂ (![y,x] : Fin 2 → Fin n → ℂ)
  · exact Schur_independent_defect_actual_range24 hn hnp B C x y hd₁ hd₂ hi
  · letI : NeZero n := ⟨Nat.ne_of_gt hnp⟩
    have h : Bᴴ*B - B*Bᴴ = rankOne y - rankOne x := by
      rw [← hd₁,← hd₂]; abel
    have hn := normal_of_dependent_rankOne_defects24 B x y hy hi h
    obtain ⟨t,ht⟩ := Module.End.exists_eigenvalue B.mulVecLin
    obtain ⟨z,hz,hz0⟩ := ht.exists_hasEigenvector
    have he : B *ᵥ z = t • z := Module.End.mem_eigenspace_iff.mp hz
    have he' := normalMatrix_conjugateEigenvector24 B t z hn he
    refine ⟨t,z,hz0,?_,?_⟩
    · exact Schur_rankOne_block_range24 B C x z hx hd₁ (star t) 0 (by rw [he',sub_self,zero_smul])
    · have hd : C-(Bᴴ)ᴴ*Bᴴ = rankOne y := by simpa using hd₂
      obtain ⟨w,hw⟩ := Schur_rankOne_block_range24 Bᴴ C y z hy hd t 0 (by simp [he])
      exact ⟨w,by simpa using hw⟩

#print axioms Schur_rankOne_defect_actual_range24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix ComplexOrder
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem normalizedSchur_kernel24 (B C : M24 ι) (w : ι ⊕ ι → ℂ) :
    Matrix.fromBlocks (1 : M24 ι) B Bᴴ C *ᵥ w = 0 ↔
      w ∘ Sum.inl = -(B *ᵥ (w ∘ Sum.inr)) ∧
      (C-Bᴴ*B) *ᵥ (w ∘ Sum.inr) = 0 := by
  rw [Matrix.fromBlocks_mulVec]
  constructor
  · intro h
    have h₁ : w ∘ Sum.inl + B *ᵥ (w ∘ Sum.inr) = 0 := by
      funext i
      simpa using congrFun h (Sum.inl i)
    have h₂ : Bᴴ *ᵥ (w ∘ Sum.inl) + C *ᵥ (w ∘ Sum.inr) = 0 := by
      funext i
      exact congrFun h (Sum.inr i)
    have ha := eq_neg_of_add_eq_zero_left h₁
    rw [ha,Matrix.mulVec_neg] at h₂
    refine ⟨ha,?_⟩
    rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec]
    simpa [sub_eq_add_neg,add_comm] using h₂
  · rintro ⟨ha,hb⟩
    rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec] at hb
    funext i
    cases i
    · simp [Matrix.one_mulVec,ha]
    · simp [ha,Matrix.mulVec_neg,← sub_eq_add_neg,add_comm,sub_eq_add_neg] at hb ⊢
      exact congrFun hb _

theorem normalizedSchur_rank24 (B C : M24 ι) :
    (Matrix.fromBlocks (1 : M24 ι) B Bᴴ C).rank =
      Fintype.card ι + (C-Bᴴ*B).rank := by
  let H := Matrix.fromBlocks (1 : M24 ι) B Bᴴ C
  let S := C-Bᴴ*B
  let E : LinearMap.ker H.mulVecLin ≃ₗ[ℂ] LinearMap.ker S.mulVecLin := {
    toFun := fun w =>
      ⟨w.val ∘ Sum.inr,((normalizedSchur_kernel24 B C w.val).mp w.property).2⟩
    invFun := fun z =>
      ⟨Sum.elim (-(B *ᵥ z.val)) z.val,
        (normalizedSchur_kernel24 B C _).mpr (by
          simp only [Function.comp_def,Sum.elim_inl,Sum.elim_inr]
          exact ⟨trivial,z.property⟩)⟩
    left_inv := by
      intro w
      apply Subtype.ext
      funext i
      cases i with
      | inl i => exact (congrFun ((normalizedSchur_kernel24 B C w.val).mp w.property).1 i).symm
      | inr i => rfl
    right_inv := by intro w; rfl
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hk := E.finrank_eq
  have hrH := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  have hrS := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_sum] at hrH
  rw [Module.finrank_fintype_fun_eq_card] at hrS
  change H.rank + _ = _ at hrH
  change S.rank + _ = _ at hrS
  change H.rank = Fintype.card ι + S.rank
  omega

#print axioms normalizedSchur_rank24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix ComplexOrder BigOperators
theorem psd_rectangular_gram24 {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (hc : A.rank = Fintype.card κ) :
    ∃ G : Matrix κ ι ℂ, Gᴴ * G = A := by
  classical
  let H := hA.isHermitian
  let U := (H.eigenvectorUnitary : Matrix ι ι ℂ)
  let S := {i : ι // H.eigenvalues i ≠ 0}
  let e : κ ≃ S := Fintype.equivOfCardEq (hc.symm.trans H.rank_eq_card_non_zero_eigs)
  let G : Matrix κ ι ℂ := fun j i =>
    (Real.sqrt (H.eigenvalues (e j).val) : ℂ) * star (U i (e j).val)
  refine ⟨G,?_⟩
  conv_rhs => rw [H.spectral_theorem]
  ext i k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose]
  -- Explicitly diagonalize only the term on the right.
  simp only [← Matrix.mul_apply, Matrix.mul_diagonal]
  change (∑ j : κ, star (G j i) * G j k) = _
  let t (j : ι) := U i j * (H.eigenvalues j : ℂ) * star (U k j)
  change _ = ∑ j, t j
  calc
    _ = ∑ j : κ, t (e j).val := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [G,t]
      have hsq : (Real.sqrt (H.eigenvalues (e j).val) : ℂ)^2 =
          (H.eigenvalues (e j).val : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (hA.eigenvalues_nonneg _)]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
      rw [← hsq]
      ring
    _ = ∑ j : S, t j.val := Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun j => H.eigenvalues j ≠ 0)
        (by simp) t]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      have hz : H.eigenvalues j = 0 := by simpa using hj
      simp [t,hz]


end ChenDokovic

namespace ChenDokovic
open scoped Matrix ComplexOrder
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem positive_rank_one_is_projector24 (S : M24 ι) (hs : S.PosSemidef)
    (hr : S.rank = 1) : ∃ z : ι → ℂ, z ≠ 0 ∧ S = rankOne z := by
  obtain ⟨G,hG⟩ := psd_rectangular_gram24 (κ := Unit) S hs (by simpa using hr)
  let z := fun i => star (G () i)
  have hz : S = rankOne z := by
    rw [← hG]
    ext i j
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,rankOne,z]
  have hn : z ≠ 0 := by
    intro he
    rw [hz,he,show rankOne (0 : ι → ℂ) = 0 by ext <;> simp [rankOne],Matrix.rank_zero] at hr
    omega
  exact ⟨z,hn,hz⟩

theorem normalized_ppt44_product_ray24 {n : ℕ} (hn : n < 4) (hnp : 0 < n) (B C : M24 (Fin n))
    (h₁ : (Matrix.fromBlocks (1 : M24 (Fin n)) B Bᴴ C).PosSemidef)
    (h₂ : (Matrix.fromBlocks (1 : M24 (Fin n)) Bᴴ B C).PosSemidef)
    (r₁ : (Matrix.fromBlocks (1 : M24 (Fin n)) B Bᴴ C).rank = n+1)
    (r₂ : (Matrix.fromBlocks (1 : M24 (Fin n)) Bᴴ B C).rank = n+1) :
    ∃ (t : ℂ) (z : Fin n → ℂ), z ≠ 0 ∧
      (∃ u, Matrix.fromBlocks (1 : M24 (Fin n)) B Bᴴ C *ᵥ u = Sum.elim z (star t • z)) ∧
      (∃ v, Matrix.fromBlocks (1 : M24 (Fin n)) Bᴴ B C *ᵥ v = Sum.elim z (t • z)) := by
  letI : Invertible (1 : M24 (Fin n)) := invertibleOne
  have hs₁ : (C-Bᴴ*B).PosSemidef := by
    simpa using (Matrix.PosDef.fromBlocks₁₁ B C Matrix.PosDef.one).mp h₁
  have hs₂ : (C-B*Bᴴ).PosSemidef := by
    have ht : (Matrix.fromBlocks (1 : M24 (Fin n)) Bᴴ (Bᴴ)ᴴ C).PosSemidef := by simpa using h₂
    simpa using (Matrix.PosDef.fromBlocks₁₁ Bᴴ C Matrix.PosDef.one).mp ht
  have hr₁ := normalizedSchur_rank24 B C
  have hr₂ := normalizedSchur_rank24 Bᴴ C
  rw [r₁] at hr₁
  rw [Matrix.conjTranspose_conjTranspose,r₂] at hr₂
  simp only [Fintype.card_fin] at hr₁ hr₂
  obtain ⟨x,hx,hd₁⟩ := positive_rank_one_is_projector24 _ hs₁ (by omega)
  obtain ⟨y,hy,hd₂⟩ := positive_rank_one_is_projector24 _ hs₂ (by omega)
  exact Schur_rankOne_defect_actual_range24 hn hnp B C x y hx hy hd₁ hd₂

#print axioms normalized_ppt44_product_ray24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix ComplexOrder
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def sameBobFilter44 (K : M24 ι) : M24 (ι ⊕ ι) :=
  Matrix.fromBlocks K 0 0 K

theorem sameBobFilter44_adjoint (K : M24 ι) :
    (sameBobFilter44 K)ᴴ = sameBobFilter44 Kᴴ := by
  simp [sameBobFilter44,Matrix.fromBlocks_conjTranspose]

theorem sameBobFilter44_mul (K L : M24 ι) :
    sameBobFilter44 K * sameBobFilter44 L = sameBobFilter44 (K*L) := by
  simp [sameBobFilter44,Matrix.fromBlocks_multiply]

theorem sameBobFilter44_one : sameBobFilter44 (1 : M24 ι) = 1 := by
  exact Matrix.fromBlocks_one

theorem sameBobFilter44_action (K : M24 ι) (u v : ι → ℂ) :
    sameBobFilter44 K *ᵥ Sum.elim u v = Sum.elim (K*ᵥu) (K*ᵥv) := by
  ext i
  cases i <;> simp [sameBobFilter44,Matrix.fromBlocks_mulVec,Function.comp_def]

theorem sameBobFilter44_congruence (K A B C D : M24 ι) :
    (sameBobFilter44 K)ᴴ * Matrix.fromBlocks A B C D * sameBobFilter44 K =
      Matrix.fromBlocks (Kᴴ*A*K) (Kᴴ*B*K) (Kᴴ*C*K) (Kᴴ*D*K) := by
  simp [sameBobFilter44,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]

theorem sameBobFilter44_unitDet (K : M24 ι) (hk : IsUnit K.det) :
    IsUnit (sameBobFilter44 K).det := by
  have h : sameBobFilter44 K * sameBobFilter44 K⁻¹ = 1 := by
    rw [sameBobFilter44_mul,Matrix.mul_nonsing_inv _ hk,sameBobFilter44_one]
  exact Matrix.isUnit_det_of_right_inverse h

theorem invertible_psd_corner_filter24 (A : M24 ι)
    (ha : A.PosSemidef) (hua : IsUnit A.det) :
    ∃ K L : M24 ι, IsUnit K.det ∧ K*L=1 ∧ L*K=1 ∧ Kᴴ*A*K=1 := by
  have hrk := Matrix.rank_of_isUnit A ((Matrix.isUnit_iff_isUnit_det A).mpr hua)
  obtain ⟨G,hG⟩ := psd_rectangular_gram24 (κ := ι) A ha hrk
  have hu : IsUnit G.det := by
    rw [← hG,Matrix.det_mul] at hua
    exact isUnit_of_mul_isUnit_right hua
  have h₁ := Matrix.mul_nonsing_inv G hu
  have h₂ := Matrix.nonsing_inv_mul G hu
  have h₃ : (G⁻¹)ᴴ * Gᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul,h₁,Matrix.conjTranspose_one]
  refine ⟨G⁻¹,G,?_,h₂,h₁,?_⟩
  · exact Matrix.isUnit_det_of_right_inverse h₂
  · rw [← hG,← mul_assoc,h₃,one_mul,h₁]

#print axioms invertible_psd_corner_filter24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix ComplexOrder

set_option maxRecDepth 2048 in
theorem ppt44_invertible_first_corner_product_ray24 {n : ℕ} (hn : n < 4) (hnp : 0 < n) (A B C : M24 (Fin n))
    (h₁ : (Matrix.fromBlocks A B Bᴴ C).PosSemidef)
    (h₂ : (Matrix.fromBlocks A Bᴴ B C).PosSemidef)
    (r₁ : (Matrix.fromBlocks A B Bᴴ C).rank = n+1)
    (r₂ : (Matrix.fromBlocks A Bᴴ B C).rank = n+1)
    (ha : IsUnit A.det) :
    ∃ (t : ℂ) (z : Fin n → ℂ), z ≠ 0 ∧
      (∃ u, Matrix.fromBlocks A B Bᴴ C *ᵥ u = Sum.elim z (star t • z)) ∧
      (∃ v, Matrix.fromBlocks A Bᴴ B C *ᵥ v = Sum.elim z (t • z)) := by
  have hA : A.PosSemidef := by
    simpa [Matrix.submatrix,Matrix.fromBlocks] using h₁.submatrix (Sum.inl : Fin n → Fin n ⊕ Fin n)
  obtain ⟨K,L,hK,hKL,hLK,hI⟩ := invertible_psd_corner_filter24 A hA ha
  let E := sameBobFilter44 K
  let F := sameBobFilter44 L
  let M := Matrix.fromBlocks A B Bᴴ C
  let P := Matrix.fromBlocks A Bᴴ B C
  let D := Kᴴ*B*K
  let S := Kᴴ*C*K
  have hD : Dᴴ = Kᴴ*Bᴴ*K := by simp [D,Matrix.conjTranspose_mul,mul_assoc]
  have hM : Eᴴ*M*E = Matrix.fromBlocks (1 : M24 (Fin n)) D Dᴴ S := by
    dsimp [E,M,D,S]
    rw [sameBobFilter44_congruence,hI]
    simp [Matrix.conjTranspose_mul,mul_assoc]
  have hP : Eᴴ*P*E = Matrix.fromBlocks (1 : M24 (Fin n)) Dᴴ D S := by
    dsimp [E,P,D,S]
    rw [sameBobFilter44_congruence,hI]
    simp [Matrix.conjTranspose_mul,mul_assoc]
  have hEF : E*F=1 := by
    dsimp [E,F]
    rw [sameBobFilter44_mul,hKL,sameBobFilter44_one]
  have hu := Matrix.isUnit_det_of_right_inverse hEF
  have htu : IsUnit Eᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hu.map (starRingEnd ℂ)
  have hrr (T : M24 (Fin n ⊕ Fin n)) : (Eᴴ*T*E).rank=T.rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hu,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ htu]
  obtain ⟨t,z,hz,⟨u,hu'⟩,⟨v,hv'⟩⟩ := normalized_ppt44_product_ray24 hn hnp D S
    (hM ▸ h₁.conjTranspose_mul_mul_same E) (hP ▸ h₂.conjTranspose_mul_mul_same E)
    (hM ▸ (hrr M).trans r₁) (hP ▸ (hrr P).trans r₂)
  have hF : Fᴴ*Eᴴ=1 := by
    rw [← Matrix.conjTranspose_mul]
    dsimp [E,F]
    rw [sameBobFilter44_mul,hKL,sameBobFilter44_one,Matrix.conjTranspose_one]
  have hz' : Lᴴ *ᵥ z ≠ 0 := by
    intro hh
    have hr : Kᴴ*Lᴴ=1 := by
      rw [← Matrix.conjTranspose_mul,hLK,Matrix.conjTranspose_one]
    have hz0 := congrArg (fun w => Kᴴ *ᵥ w) hh
    change Kᴴ *ᵥ (Lᴴ *ᵥ z) = Kᴴ *ᵥ 0 at hz0
    rw [Matrix.mulVec_mulVec,hr,Matrix.one_mulVec,Matrix.mulVec_zero] at hz0
    exact hz hz0
  have lift (T : M24 (Fin n ⊕ Fin n)) (a : ℂ) (w : Fin n ⊕ Fin n → ℂ)
      (hw : (Eᴴ*T*E) *ᵥ w = Sum.elim z (a • z)) :
      T *ᵥ (E *ᵥ w) = Sum.elim (Lᴴ *ᵥ z) (a • (Lᴴ *ᵥ z)) := by
    have hq := congrArg (fun v => Fᴴ *ᵥ v) hw
    simp only [Matrix.mulVec_mulVec,mul_assoc] at hq
    rw [← mul_assoc Fᴴ Eᴴ,hF,one_mul,← Matrix.mulVec_mulVec] at hq
    rw [show Fᴴ = sameBobFilter44 Lᴴ from sameBobFilter44_adjoint L,
      sameBobFilter44_action,Matrix.mulVec_smul] at hq
    exact hq
  exact ⟨t,Lᴴ *ᵥ z,hz',⟨E *ᵥ u,lift M (star t) u (hM.symm ▸ hu')⟩,
    ⟨E *ᵥ v,lift P t v (hP.symm ▸ hv')⟩⟩

#print axioms ppt44_invertible_first_corner_product_ray24
end ChenDokovic





namespace ChenDokovic
open scoped BigOperators Matrix ComplexOrder

section RankReduction
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rankOneUnit_idempotent24 (v : ι → ℂ) (hv : UnitVector v) :
    IsIdempotentElem (rankOne v) := by
  have hn : star v ⬝ᵥ v = 1 := by
    have he (i : ι) : star v i * v i = (Complex.normSq (v i) : ℂ) := by
      simp only [Pi.star_apply]
      rw [mul_comm]
      exact Complex.mul_conj _
    unfold dotProduct
    simp_rw [he]
    exact_mod_cast hv
  change Matrix.vecMulVec v (star v) * Matrix.vecMulVec v (star v) =
    Matrix.vecMulVec v (star v)
  rw [Matrix.vecMulVec_mul_vecMulVec,hn,one_smul]

theorem rankOneUnit_complement_psd24 (v : ι → ℂ) (hv : UnitVector v) :
    (1-rankOne v).PosSemidef := by
  let P := (1 : Matrix ι ι ℂ)-rankOne v
  have hp : Pᴴ = P := by
    ext i j
    by_cases hij : i=j <;> simp [P,Matrix.conjTranspose_apply,rankOne,mul_comm,eq_comm,hij]
  have hi : IsIdempotentElem P := (rankOneUnit_idempotent24 v hv).one_sub
  have he : Pᴴ * P = P := by rw [hp]; exact hi.eq
  change P.PosSemidef
  rw [← he]
  exact Matrix.posSemidef_conjTranspose_mul_self P

theorem gram_rankOne_update24 (C : Matrix ι ι ℂ) (v : ι → ℂ) :
    Cᴴ * (1-rankOne v) * C = Cᴴ * C - rankOne (Cᴴ *ᵥ v) := by
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
  congr 1
  change Cᴴ * Matrix.vecMulVec v (star v) * C =
    Matrix.vecMulVec (Cᴴ *ᵥ v) (star (Cᴴ *ᵥ v))
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
  congr 1
  rw [Matrix.star_mulVec]
  simp

theorem gram_subtract_unit_rankOne_psd24 (C : Matrix ι ι ℂ)
    (v : ι → ℂ) (hv : UnitVector v) :
    (Cᴴ * C - rankOne (Cᴴ *ᵥ v)).PosSemidef := by
  rw [← gram_rankOne_update24]
  exact (rankOneUnit_complement_psd24 v hv).conjTranspose_mul_mul_same C

theorem gram_subtract_unit_rankOne_kernel24 (C : Matrix ι ι ℂ)
    (v x : ι → ℂ) (hv : UnitVector v) (hx : C *ᵥ x=v) :
    (Cᴴ * C - rankOne (Cᴴ *ᵥ v)) *ᵥ x = 0 := by
  have hn : star v ⬝ᵥ v = 1 := by
    have he (i : ι) : star v i * v i = (Complex.normSq (v i) : ℂ) := by
      simp only [Pi.star_apply]
      rw [mul_comm]
      exact Complex.mul_conj _
    unfold dotProduct
    simp_rw [he]
    exact_mod_cast hv
  rw [← gram_rankOne_update24,← Matrix.mulVec_mulVec, hx,← Matrix.mulVec_mulVec,
    Matrix.sub_mulVec,Matrix.one_mulVec]
  change Cᴴ *ᵥ (v - Matrix.vecMulVec v (star v) *ᵥ v) = _
  rw [Matrix.vecMulVec_mulVec,hn]
  simp


theorem psd_rankOne_saturating_subtract24 (M : Matrix ι ι ℂ)
    (hM : M.PosSemidef) (x : ι → ℂ) (d : ℝ) (hd : 0 < d)
    (hx : star x ⬝ᵥ (M *ᵥ x) = (d : ℂ)) :
    let q : ℂ := ((Real.sqrt d)⁻¹ : ℝ)
    let y := q • (M *ᵥ x)
    (M - rankOne y).PosSemidef ∧ (M - rankOne y) *ᵥ x = 0 := by
  dsimp
  let r : ℝ := (Real.sqrt d)⁻¹
  have hr : r ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hd)
  obtain ⟨C,hC⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hM
  let w := C *ᵥ x
  have hs : (∑ i, Complex.normSq (w i)) = d := by
    have hh : star w ⬝ᵥ w = (d : ℂ) := by
      rw [← hx,hC,← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star x) Cᴴ]
      rw [show star x ᵥ* Cᴴ = star w from (Matrix.star_mulVec C x).symm]
    have hre (i : ι) : star w i * w i = (Complex.normSq (w i) : ℂ) := by
      rw [mul_comm]
      exact Complex.mul_conj _
    unfold dotProduct at hh
    simp_rw [hre,← Complex.ofReal_sum] at hh
    exact_mod_cast hh
  let v := (r : ℂ) • w
  have hv : UnitVector v := by
    have hrq : Complex.normSq (r : ℂ) * d = 1 := by
      rw [Complex.normSq_ofReal]
      rw [← pow_two]
      dsimp [r]
      rw [inv_pow,Real.sq_sqrt hd.le,inv_mul_cancel₀ hd.ne']
    unfold UnitVector
    change (∑ i, Complex.normSq ((r : ℂ) * w i)) = 1
    simp_rw [Complex.normSq_mul,← Finset.mul_sum,hs,hrq]
  have hvec : Cᴴ *ᵥ v = (r : ℂ) • (M *ᵥ x) := by
    rw [hC,← Matrix.mulVec_mulVec,← Matrix.mulVec_smul]
  have hk := gram_subtract_unit_rankOne_kernel24 C v ((r : ℂ) • x) hv
    (by rw [Matrix.mulVec_smul])
  have hp := gram_subtract_unit_rankOne_psd24 C v hv
  rw [hvec,← hC] at hp hk
  refine ⟨hp,?_⟩
  rw [Matrix.mulVec_smul] at hk
  exact (smul_eq_zero.mp hk).resolve_left (by exact_mod_cast hr)

theorem psd_bottom_product_kernel24 (A B C D : Matrix ι ι ℂ)
    (hp : (Matrix.fromBlocks A B C D).PosSemidef)
    (v : ι → ℂ) (hv : D *ᵥ v = 0) :
    B *ᵥ v = 0 := by
  let x : ι ⊕ ι → ℂ := Sum.elim 0 v
  have hx : (Matrix.fromBlocks A B C D) *ᵥ x = Sum.elim (B *ᵥ v) 0 := by
    rw [Matrix.fromBlocks_mulVec]
    simp [x,Function.comp_def,hv, ← Pi.zero_def]
  have hz : star x ⬝ᵥ ((Matrix.fromBlocks A B C D) *ᵥ x) = 0 := by
    rw [hx]
    simp [x,dotProduct,Fintype.sum_sum_type]
  have hk := (hp.dotProduct_mulVec_zero_iff x).mp hz
  rw [hx] at hk
  funext i
  exact congrFun hk (Sum.inl i)

theorem ppt_bottom_product_kernel_cross_zero24 (A C D : Matrix ι ι ℂ)
    (hp : (Matrix.fromBlocks A Cᴴ C D).PosSemidef)
    (hpt : (Matrix.fromBlocks A C Cᴴ D).PosSemidef)
    (v : ι → ℂ) (hv : D *ᵥ v = 0) :
    C *ᵥ v = 0 ∧ Cᴴ *ᵥ v = 0 :=
  ⟨psd_bottom_product_kernel24 A C Cᴴ D hpt v hv,
   psd_bottom_product_kernel24 A Cᴴ C D hp v hv⟩

theorem ppt_bottom_kernel_other_coordinate24 (A C D : Matrix ι ι ℂ)
    (hp : (Matrix.fromBlocks A Cᴴ C D).PosSemidef)
    (hpt : (Matrix.fromBlocks A C Cᴴ D).PosSemidef)
    (v : ι → ℂ) (hv : D *ᵥ v = 0) :
    (Matrix.fromBlocks A Cᴴ C D) *ᵥ (Sum.elim v 0) = Sum.elim (A *ᵥ v) 0 ∧
    (Matrix.fromBlocks A C Cᴴ D) *ᵥ (Sum.elim v 0) = Sum.elim (A *ᵥ v) 0 := by
  obtain ⟨hc,hct⟩ := ppt_bottom_product_kernel_cross_zero24 A C D hp hpt v hv
  simp [Matrix.fromBlocks_mulVec,Function.comp_def,hc,hct, ← Pi.zero_def]

#print axioms ppt_bottom_kernel_other_coordinate24

theorem ppt_product_kernel_peel24 (A C D : Matrix ι ι ℂ)
    (hp : (Matrix.fromBlocks A Cᴴ C D).PosSemidef)
    (hpt : (Matrix.fromBlocks A C Cᴴ D).PosSemidef)
    (v : ι → ℂ) (hv : D *ᵥ v = 0) (d : ℝ) (hd : 0 < d)
    (hform : star v ⬝ᵥ (A *ᵥ v) = (d : ℂ)) :
    let q : ℂ := ((Real.sqrt d)⁻¹ : ℝ)
    let T := A-rankOne (q • (A *ᵥ v))
    (Matrix.fromBlocks T Cᴴ C D).PosSemidef ∧
    (Matrix.fromBlocks T C Cᴴ D).PosSemidef ∧ T *ᵥ v = 0 := by
  dsimp
  let x : ι ⊕ ι → ℂ := Sum.elim v 0
  let q : ℂ := ((Real.sqrt d)⁻¹ : ℝ)
  have ⟨ha,hb⟩ := ppt_bottom_kernel_other_coordinate24 A C D hp hpt v hv
  have hqform : star x ⬝ᵥ Sum.elim (A *ᵥ v) 0 = (d : ℂ) := by
    simpa [x,dotProduct,Fintype.sum_sum_type] using hform
  have ha' := psd_rankOne_saturating_subtract24 _ hp x d hd (ha ▸ hqform)
  have hb' := psd_rankOne_saturating_subtract24 _ hpt x d hd (hb ▸ hqform)
  dsimp at ha' hb'
  rw [show Matrix.fromBlocks A Cᴴ C D *ᵥ x = _ from ha] at ha'
  rw [show Matrix.fromBlocks A C Cᴴ D *ᵥ x = _ from hb] at hb'
  have hpull (B E : Matrix ι ι ℂ) :
      Matrix.fromBlocks A B E D - rankOne (q • Sum.elim (A *ᵥ v) 0) =
        Matrix.fromBlocks (A-rankOne (q • (A *ᵥ v))) B E D := by
    ext i j
    cases i <;> cases j <;> simp [rankOne,Matrix.sub_apply,Pi.smul_apply]
  change (_ - rankOne (q • Sum.elim (A *ᵥ v) 0)).PosSemidef ∧ _ at ha' hb'
  have hk0 : (Matrix.fromBlocks A Cᴴ C D - rankOne (q • Sum.elim (A *ᵥ v) 0)) *ᵥ x = 0 := ha'.2
  rw [hpull] at hk0
  simp only [hpull] at ha' hb'
  refine ⟨ha'.1,hb'.1,?_⟩
  funext j
  have hz := congrFun hk0 (Sum.inl j)
  simp [x,Matrix.fromBlocks_mulVec,Function.comp_def, ← Pi.zero_def] at hz
  exact hz


theorem ppt_product_kernel_reduction24 (A C D : Matrix ι ι ℂ)
    (hp : (Matrix.fromBlocks A Cᴴ C D).PosSemidef)
    (hpt : (Matrix.fromBlocks A C Cᴴ D).PosSemidef)
    (v : ι → ℂ) (hv : D *ᵥ v = 0) :
    ∃ w : ι → ℂ, let T := A-rankOne w
      (Matrix.fromBlocks T Cᴴ C D).PosSemidef ∧
      (Matrix.fromBlocks T C Cᴴ D).PosSemidef ∧
      T *ᵥ v = 0 ∧ C *ᵥ v = 0 ∧ Cᴴ *ᵥ v = 0 := by
  have hA : A.PosSemidef := by
    convert hp.submatrix (Sum.inl : ι → ι ⊕ ι) using 1
  obtain ⟨hc,hct⟩ := ppt_bottom_product_kernel_cross_zero24 A C D hp hpt v hv
  let c := star v ⬝ᵥ (A *ᵥ v)
  let d := c.re
  have hpos : 0 ≤ c := hA.2 v
  have hd : 0 ≤ d := (RCLike.nonneg_iff.mp hpos).1
  have hcEq : c = (d : ℂ) := by
    apply Complex.ext
    · simp [d]
    · simpa using (RCLike.nonneg_iff.mp hpos).2
  rcases hd.eq_or_lt with he|he
  · have hvA : A *ᵥ v = 0 := (hA.dotProduct_mulVec_zero_iff v).mp
      (by change c=0; rw [hcEq,← he]; simp)
    refine ⟨0, ?_⟩
    have hz : rankOne (0 : ι → ℂ) = 0 := by ext i j; simp [rankOne]
    simpa [hz] using And.intro hp (And.intro hpt (And.intro hvA (And.intro hc hct)))
  · obtain ⟨hP,hPT,hker⟩ := ppt_product_kernel_peel24 A C D hp hpt v hv d he hcEq
    exact ⟨(((Real.sqrt d)⁻¹ : ℝ) : ℂ) • (A *ᵥ v), hP,hPT,hker,hc,hct⟩


theorem psd_rank_lt_of_strict_ker_add24 (M S P : Matrix ι ι ℂ)
    (hS : S.PosSemidef) (hP : P.PosSemidef) (hadd : M = S+P)
    (z : ι → ℂ) (hz : S *ᵥ z=0) (hn : M *ᵥ z ≠ 0) :
    S.rank < M.rank := by
  have hle : LinearMap.ker M.mulVecLin ≤ LinearMap.ker S.mulVecLin := by
    intro x hx
    have hx0 : M *ᵥ x = 0 := hx
    have hxx : star x ⬝ᵥ (S *ᵥ x) + star x ⬝ᵥ (P *ᵥ x) = 0 := by
      rw [← dotProduct_add,← Matrix.add_mulVec,← hadd,hx0,dotProduct_zero]
    let a := star x ⬝ᵥ (S *ᵥ x)
    let b := star x ⬝ᵥ (P *ᵥ x)
    have ha := RCLike.nonneg_iff.mp (hS.2 x)
    have hb := RCLike.nonneg_iff.mp (hP.2 x)
    have hre : a.re + b.re = 0 := congrArg Complex.re hxx
    have haz : a = 0 := by
      apply Complex.ext
      · change a.re=0
        have ha' : 0 ≤ a.re := ha.1
        have hb' : 0 ≤ b.re := hb.1
        linarith
      · exact ha.2
    exact (hS.dotProduct_mulVec_zero_iff x).mp haz
  have hlt : LinearMap.ker M.mulVecLin < LinearMap.ker S.mulVecLin := by
    apply lt_of_le_of_ne hle
    intro h
    have zz : z ∈ LinearMap.ker S.mulVecLin := hz
    rw [← h] at zz
    exact hn zz
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  have hm := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hs := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
  change Module.finrank ℂ (LinearMap.range S.mulVecLin) <
    Module.finrank ℂ (LinearMap.range M.mulVecLin)
  omega

theorem ppt_product_kernel_peel_strict_rank24 (A C D : Matrix ι ι ℂ)
    (hp : (Matrix.fromBlocks A Cᴴ C D).PosSemidef)
    (hpt : (Matrix.fromBlocks A C Cᴴ D).PosSemidef)
    (v : ι → ℂ) (hv : D *ᵥ v = 0) (d : ℝ) (hd : 0 < d)
    (hform : star v ⬝ᵥ (A *ᵥ v) = (d : ℂ)) :
    let q : ℂ := ((Real.sqrt d)⁻¹ : ℝ)
    let T := A-rankOne (q • (A *ᵥ v))
    (Matrix.fromBlocks T Cᴴ C D).rank < (Matrix.fromBlocks A Cᴴ C D).rank ∧
    (Matrix.fromBlocks T C Cᴴ D).rank < (Matrix.fromBlocks A C Cᴴ D).rank := by
  dsimp
  let q : ℂ := ((Real.sqrt d)⁻¹ : ℝ)
  let w := q • (A *ᵥ v)
  let T := A-rankOne w
  let z : ι ⊕ ι → ℂ := Sum.elim v 0
  let P := rankOne (Sum.elim w (0 : ι → ℂ))
  have hP : P.PosSemidef := by
    change (Matrix.vecMulVec _ _).PosSemidef
    exact Matrix.posSemidef_vecMulVec_self_star _
  have hadd (B E : Matrix ι ι ℂ) :
      Matrix.fromBlocks A B E D = Matrix.fromBlocks T B E D + P := by
    ext i j
    cases i <;> cases j <;> simp [T,P,rankOne,Matrix.add_apply,Matrix.sub_apply]
  have ⟨hF,hFt,hx⟩ := ppt_product_kernel_peel24 A C D hp hpt v hv d hd hform
  change (Matrix.fromBlocks T Cᴴ C D).PosSemidef at hF
  change (Matrix.fromBlocks T C Cᴴ D).PosSemidef at hFt
  change T *ᵥ v = 0 at hx
  have ⟨hc,hct⟩ := ppt_bottom_product_kernel_cross_zero24 A C D hp hpt v hv
  have hA : A *ᵥ v ≠ 0 := by
    intro he
    rw [he,dotProduct_zero] at hform
    exact hd.ne' (by exact_mod_cast hform.symm)
  have hn (B E : Matrix ι ι ℂ) (he : E *ᵥ v = 0) : Matrix.fromBlocks A B E D *ᵥ z ≠ 0 := by
    intro h
    apply hA
    funext i
    have hh := congrFun h (Sum.inl i)
    simpa [z,Matrix.fromBlocks_mulVec,Function.comp_def,← Pi.zero_def] using hh
  have hz (B E : Matrix ι ι ℂ) (he : E *ᵥ v = 0) : Matrix.fromBlocks T B E D *ᵥ z = 0 := by
    simp [z,Matrix.fromBlocks_mulVec,Function.comp_def,hx,he,← Pi.zero_def]
  exact ⟨psd_rank_lt_of_strict_ker_add24 _ _ _ hF hP (hadd _ _) z (hz _ _ hc) (hn _ _ hc),
    psd_rank_lt_of_strict_ker_add24 _ _ _ hFt hP (hadd _ _) z (hz _ _ hct) (hn _ _ hct)⟩


theorem psd_range_ray_subtract_strict24 (M : Matrix ι ι ℂ)
    (hM : M.PosSemidef) (v : ι → ℂ) (hne : v ≠ 0)
    (hv : ∃ x, M *ᵥ x = v) :
    ∃ (t : ℝ), 0 < t ∧ (M - t • rankOne v).PosSemidef ∧
      (M - t • rankOne v).rank < M.rank := by
  obtain ⟨x,hx⟩ := hv
  let c := star x ⬝ᵥ (M *ᵥ x)
  let d := c.re
  have hpos : 0 ≤ c := hM.2 x
  have hdn : 0 ≤ d := (RCLike.nonneg_iff.mp hpos).1
  have hc : c = (d : ℂ) := by
    apply Complex.ext
    · simp [d]
    · simpa using (RCLike.nonneg_iff.mp hpos).2
  have hd : 0 < d := by
    refine lt_of_le_of_ne hdn ?_
    intro he
    have hz : c = 0 := by rw [hc,← he]; simp
    exact hne (hx ▸ (hM.dotProduct_mulVec_zero_iff x).mp hz)
  let r : ℝ := (Real.sqrt d)⁻¹
  let q : ℂ := r
  have hsq : r ^ 2 = d⁻¹ := by dsimp [r]; rw [inv_pow,Real.sq_sqrt hd.le]
  have hproj : rankOne (q • v) = d⁻¹ • rankOne v := by
    have hqa : q*q = (d⁻¹ : ℝ) := by
      rw [← pow_two]
      dsimp [q]
      exact_mod_cast hsq
    ext i j
    simp only [rankOne,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,Complex.real_smul]
    rw [map_mul,show starRingEnd ℂ q = q by exact Complex.conj_ofReal r, ← hqa]
    ring
  obtain ⟨hs,hz⟩ := psd_rankOne_saturating_subtract24 M hM x d hd hc
  dsimp at hs hz
  change (M - rankOne (q • (M *ᵥ x))).PosSemidef at hs
  change (M - rankOne (q • (M *ᵥ x))) *ᵥ x = 0 at hz
  rw [hx,hproj] at hs hz
  have hvP : (rankOne v).PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
  have hrP : (d⁻¹ • rankOne v).PosSemidef := hvP.smul (inv_pos.mpr hd).le
  have he : M = (M - d⁻¹ • rankOne v) + d⁻¹ • rankOne v := by abel
  exact ⟨d⁻¹,inv_pos.mpr hd,hs,psd_rank_lt_of_strict_ker_add24 _ _ _ hs hrP he x hz
    (fun h => hne (hx.symm.trans h))⟩

theorem psd_range_ray_paired_subtract24 (M P : Matrix ι ι ℂ)
    (hM : M.PosSemidef) (hP : P.PosSemidef) (v w : ι → ℂ)
    (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hv : ∃ x, M *ᵥ x = v) (hw : ∃ y, P *ᵥ y = w) :
    ∃ t : ℝ, 0 < t ∧
      (M - t • rankOne v).PosSemidef ∧ (P - t • rankOne w).PosSemidef ∧
      ((M - t • rankOne v).rank < M.rank ∨ (P - t • rankOne w).rank < P.rank) := by
  obtain ⟨a,ha,haP,haR⟩ := psd_range_ray_subtract_strict24 M hM v hv0 hv
  obtain ⟨b,hb,hbP,hbR⟩ := psd_range_ray_subtract_strict24 P hP w hw0 hw
  let t := min a b
  have ht : 0 < t := lt_min ha hb
  have hand (A B : Matrix ι ι ℂ) (s : ℝ) (hs : 0 < s) (hts : t ≤ s)
      (h₁ : A.PosSemidef) (h₂ : (A - s • B).PosSemidef) :
      (A - t • B).PosSemidef := by
    have ht1 : t/s ≤ (1 : ℝ) := (div_le_iff₀ hs).2 (by simpa using hts)
    have hh := (h₁.smul (sub_nonneg.mpr ht1)).add
      (h₂.smul (div_nonneg ht.le hs.le))
    convert hh using 1
    rw [smul_sub,sub_smul,one_smul,smul_smul,div_mul_cancel₀ _ hs.ne']
    abel
  refine ⟨t,ht,hand _ _ a ha (min_le_left ..) hM haP,hand _ _ b hb (min_le_right ..) hP hbP,?_⟩
  rcases le_total a b with h|h
  · exact Or.inl (by simpa [t,min_eq_left h] using haR)
  · exact Or.inr (by simpa [t,min_eq_right h] using hbR)


theorem psd_rank_le_of_add24 (M S P : Matrix ι ι ℂ)
    (hS : S.PosSemidef) (hP : P.PosSemidef) (hadd : M = S+P) :
    S.rank ≤ M.rank := by
  have hle : LinearMap.ker M.mulVecLin ≤ LinearMap.ker S.mulVecLin := by
    intro x hx
    have hx0 : M *ᵥ x = 0 := hx
    have hxx : star x ⬝ᵥ (S *ᵥ x) + star x ⬝ᵥ (P *ᵥ x) = 0 := by
      rw [← dotProduct_add,← Matrix.add_mulVec,← hadd,hx0,dotProduct_zero]
    let a := star x ⬝ᵥ (S *ᵥ x)
    let b := star x ⬝ᵥ (P *ᵥ x)
    have ha := RCLike.nonneg_iff.mp (hS.2 x)
    have hb := RCLike.nonneg_iff.mp (hP.2 x)
    have hre : a.re + b.re = 0 := congrArg Complex.re hxx
    have haz : a = 0 := by
      apply Complex.ext
      · change a.re=0
        have ha' : 0 ≤ a.re := ha.1
        have hb' : 0 ≤ b.re := hb.1
        linarith
      · exact ha.2
    exact (hS.dotProduct_mulVec_zero_iff x).mp haz

  have hdim := Submodule.finrank_mono hle
  have hm := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hs := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
  change Module.finrank ℂ (LinearMap.range S.mulVecLin) ≤
    Module.finrank ℂ (LinearMap.range M.mulVecLin)
  omega

def alicePTBlocks24 (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₂₁ M.toBlocks₁₂ M.toBlocks₂₂

def aliceProductVec24 (a b : ℂ) (v : ι → ℂ) : ι ⊕ ι → ℂ :=
  Sum.elim (fun i => a*v i) (fun i => b*v i)

theorem alicePTBlocks_product24 (a b : ℂ) (v : ι → ℂ) :
    alicePTBlocks24 (rankOne (aliceProductVec24 a b v)) =
    rankOne (aliceProductVec24 (star a) (star b) v) := by
  ext i j
  cases i <;> cases j <;> simp [alicePTBlocks24,aliceProductVec24,rankOne,Complex.star_def,Matrix.toBlocks₁₁,Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,Matrix.toBlocks₂₂,Matrix.submatrix] <;> ring

theorem alicePTBlocks_sub_real24 (M N : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (t : ℝ) :
    alicePTBlocks24 (M - t • N) = alicePTBlocks24 M - t • alicePTBlocks24 N := by
  ext i j
  cases i <;> cases j <;> rfl

theorem ppt_product_ray_birank_descent24 (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (hm : M.PosSemidef) (hp : (alicePTBlocks24 M).PosSemidef)
    (a b : ℂ) (v : ι → ℂ) (hab : a≠0 ∨ b≠0) (hv0 : v≠0)
    (hx : ∃ x, M *ᵥ x = aliceProductVec24 a b v)
    (hy : ∃ y, (alicePTBlocks24 M) *ᵥ y = aliceProductVec24 (star a) (star b) v) :
    ∃ t : ℝ, 0<t ∧
      let S := M - t • rankOne (aliceProductVec24 a b v)
      S.PosSemidef ∧ (alicePTBlocks24 S).PosSemidef ∧
      S.rank + (alicePTBlocks24 S).rank < M.rank + (alicePTBlocks24 M).rank := by
  have hn (c d : ℂ) (h : c ≠ 0 ∨ d ≠ 0) : aliceProductVec24 c d v ≠ 0 := by
    intro hz
    apply hv0
    funext i
    rcases h with he|he
    · exact (mul_eq_zero.mp (show c*v i=0 from congrFun hz (Sum.inl i))).resolve_left he
    · exact (mul_eq_zero.mp (show d*v i=0 from congrFun hz (Sum.inr i))).resolve_left he
  obtain ⟨t,ht,hS,hT,hdesc⟩ := psd_range_ray_paired_subtract24 M (alicePTBlocks24 M) hm hp
    _ _ (hn _ _ hab) (hn _ _ (by simpa using hab)) hx hy
  refine ⟨t,ht,hS,?_⟩
  dsimp
  rw [alicePTBlocks_sub_real24,alicePTBlocks_product24]
  refine ⟨hT,?_⟩
  have hmono (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (x : ι ⊕ ι → ℂ)
      (h : (A - t • rankOne x).PosSemidef) : (A - t • rankOne x).rank ≤ A.rank := by
    apply psd_rank_le_of_add24 A _ (t • rankOne x) h
      ((Matrix.posSemidef_vecMulVec_self_star x).smul ht.le)
    abel
  have hle1 := hmono _ _ hS
  have hle2 := hmono _ _ hT
  rcases hdesc with h|h <;> omega

#print axioms ppt_product_ray_birank_descent24

#print axioms psd_range_ray_paired_subtract24
#print axioms psd_range_ray_subtract_strict24
#print axioms ppt_product_kernel_peel_strict_rank24
#print axioms ppt_product_kernel_reduction24
#print axioms ppt_product_kernel_peel24
#print axioms psd_rankOne_saturating_subtract24
#print axioms gram_subtract_unit_rankOne_psd24
#print axioms gram_subtract_unit_rankOne_kernel24

inductive AliceProductCone24 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ → Prop
  | zero : AliceProductCone24 0
  | add_ray (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (a b : ℂ)
      (v : ι → ℂ) (t : ℝ) (ht : 0 ≤ t)
      (hM : AliceProductCone24 M) :
      AliceProductCone24 (M + t • rankOne (aliceProductVec24 a b v))

theorem ppt_separable_of_compatible_ray_or_cone24
    (step : ∀ M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ,
      M.PosSemidef → (alicePTBlocks24 M).PosSemidef →
      AliceProductCone24 M ∨
      ∃ (a b : ℂ) (v : ι → ℂ), (a ≠ 0 ∨ b ≠ 0) ∧ v ≠ 0 ∧
      (∃ x, M *ᵥ x = aliceProductVec24 a b v) ∧
      (∃ y, (alicePTBlocks24 M) *ᵥ y =
        aliceProductVec24 (star a) (star b) v))
    (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (hm : M.PosSemidef) (hp : (alicePTBlocks24 M).PosSemidef) :
    AliceProductCone24 M := by
  suffices ∀ n : ℕ, ∀ A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ,
      A.rank + (alicePTBlocks24 A).rank = n →
      A.PosSemidef → (alicePTBlocks24 A).PosSemidef → AliceProductCone24 A by
    exact this _ M rfl hm hp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hn hA hP
    rcases step A hA hP with hcone | ⟨a,b,v,hab,hv,hx,hy⟩
    · exact hcone
    · obtain ⟨t,ht,hs,hts,hrank⟩ :=
        ppt_product_ray_birank_descent24 A hA hP a b v hab hv hx hy
      let S := A - t • rankOne (aliceProductVec24 a b v)
      have hlt : S.rank + (alicePTBlocks24 S).rank < n := hn ▸ hrank
      have hS := ih _ hlt S rfl hs hts
      have he : S + t • rankOne (aliceProductVec24 a b v) = A := by
        dsimp [S]
        abel
      rw [← he]
      exact AliceProductCone24.add_ray S a b v t ht.le hS

#print axioms ppt_separable_of_compatible_ray_or_cone24

end RankReduction
end ChenDokovic




namespace ChenDokovic
open scoped Matrix ComplexOrder BigOperators InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem unitary_column_extension24 (j : ι) (v : ι → ℂ) (hv : UnitVector v) :
    ∃ U : Matrix ι ι ℂ, Uᴴ * U = 1 ∧ U*Uᴴ = 1 ∧
      U *ᵥ Pi.single j 1 = v := by
  let w : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hi : inner ℂ w w = 1 := by
    rw [PiLp.inner_apply]
    change (∑ i, inner ℂ (v i) (v i)) = 1
    simp_rw [RCLike.inner_apply']
    change (∑ i, star (v i) * v i) = 1
    have h (i : ι) : star (v i) * v i = (Complex.normSq (v i) : ℂ) := by
      rw [mul_comm]
      exact Complex.mul_conj _
    simp_rw [h,← Complex.ofReal_sum]
    exact_mod_cast hv
  let S : Set ι := {j}
  let f : ι → EuclideanSpace ℂ ι := fun _ => w
  have ho : Orthonormal ℂ (S.restrict f) := by
    rw [orthonormal_iff_ite]
    intro a b
    have h : a = b := by
      apply Subtype.ext
      exact (show a.val = j from a.property).trans (show b.val = j from b.property).symm
    simp [f,Set.restrict,hi,h]
  obtain ⟨B,hB⟩ := ho.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let U := (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix B.toBasis
  have hu := (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary B
  refine ⟨U,Matrix.mem_unitaryGroup_iff'.mp hu,Matrix.mem_unitaryGroup_iff.mp hu,?_⟩
  rw [Matrix.mulVec_single_one,Matrix.col]
  funext i
  change (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix B.toBasis i j = _
  rw [Module.Basis.toMatrix_apply]
  change (EuclideanSpace.basisFun ι ℂ).repr (B j) i = _
  rw [EuclideanSpace.basisFun_repr, hB j (by simp [S])]
  rfl

def bobUnitaryBlock24 (U : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks U 0 0 U

theorem bobUnitaryBlock_conj24 (U : Matrix ι ι ℂ) :
    (bobUnitaryBlock24 U)ᴴ = bobUnitaryBlock24 Uᴴ := by
  ext i j
  cases i <;> cases j <;> simp [bobUnitaryBlock24,Matrix.conjTranspose_apply]

theorem bobUnitaryBlock_congruence24 (U A B C D : Matrix ι ι ℂ) :
    (bobUnitaryBlock24 U)ᴴ * Matrix.fromBlocks A B C D * bobUnitaryBlock24 U =
      Matrix.fromBlocks (Uᴴ*A*U) (Uᴴ*B*U) (Uᴴ*C*U) (Uᴴ*D*U) := by
  rw [bobUnitaryBlock_conj24]
  simp [bobUnitaryBlock24,Matrix.fromBlocks_multiply]

theorem ppt_bob_unitary_local_kernel24 (A C D : Matrix ι ι ℂ)
    (hp : (Matrix.fromBlocks A Cᴴ C D).PosSemidef)
    (hpt : (Matrix.fromBlocks A C Cᴴ D).PosSemidef)
    (j : ι) (v : ι → ℂ) (hv : UnitVector v) (hAv : A *ᵥ v = 0)
    (hCv : C *ᵥ v = 0) (hCtv : Cᴴ *ᵥ v = 0) (hDv : D *ᵥ v = 0) :
    ∃ U : Matrix ι ι ℂ, Uᴴ*U=1 ∧ U*Uᴴ=1 ∧
      let A' := Uᴴ*A*U
      let C' := Uᴴ*C*U
      let D' := Uᴴ*D*U
      (Matrix.fromBlocks A' C'ᴴ C' D').PosSemidef ∧
      (Matrix.fromBlocks A' C' C'ᴴ D').PosSemidef ∧
      (Matrix.fromBlocks A' C'ᴴ C' D').rank = (Matrix.fromBlocks A Cᴴ C D).rank ∧
      (Matrix.fromBlocks A' C' C'ᴴ D').rank = (Matrix.fromBlocks A C Cᴴ D).rank ∧
      A' *ᵥ Pi.single j 1 = 0 ∧ C' *ᵥ Pi.single j 1 = 0 ∧
        C'ᴴ *ᵥ Pi.single j 1 = 0 ∧ D' *ᵥ Pi.single j 1 = 0 := by
  obtain ⟨U,hu,hu',hj⟩ := unitary_column_extension24 j v hv
  refine ⟨U,hu,hu',?_⟩
  dsimp
  have hc : (Uᴴ*C*U)ᴴ = Uᴴ*Cᴴ*U := by
    simp [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [hc,← bobUnitaryBlock_congruence24,← bobUnitaryBlock_congruence24]
  have he : (bobUnitaryBlock24 U)ᴴ * bobUnitaryBlock24 U = 1 := by
    rw [bobUnitaryBlock_conj24]
    simp [bobUnitaryBlock24,Matrix.fromBlocks_multiply,hu,Matrix.fromBlocks_one]
  have hdP : ((bobUnitaryBlock24 U)ᴴ).det * (bobUnitaryBlock24 U).det = 1 := by
    rw [← Matrix.det_mul,he,Matrix.det_one]
  have hU : IsUnit (bobUnitaryBlock24 U).det :=
    isUnit_of_mul_isUnit_right (hdP ▸ isUnit_one)
  have hUt : IsUnit ((bobUnitaryBlock24 U)ᴴ).det := by
    rw [Matrix.det_conjTranspose]
    exact hU.star
  have hRank (H : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
      ((bobUnitaryBlock24 U)ᴴ * H * bobUnitaryBlock24 U).rank = H.rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hU, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hUt]
  have hz (H : Matrix ι ι ℂ) (hh : H *ᵥ v = 0) : (Uᴴ*H*U) *ᵥ Pi.single j 1 = 0 := by
    rw [← Matrix.mulVec_mulVec,hj,← Matrix.mulVec_mulVec,hh,Matrix.mulVec_zero]
  exact ⟨hp.conjTranspose_mul_mul_same _,hpt.conjTranspose_mul_mul_same _,hRank _,hRank _,
    hz _ hAv,hz _ hCv,hz _ hCtv,hz _ hDv⟩

def keepBobSum24 : ι ⊕ ι → (ι ⊕ Unit) ⊕ (ι ⊕ Unit) :=
  Sum.map Sum.inl Sum.inl

def readBobSum24 : (ι ⊕ Unit) ⊕ (ι ⊕ Unit) → Option (ι ⊕ ι)
  | .inl (.inl i) => some (.inl i)
  | .inr (.inl i) => some (.inr i)
  | _ => none

def liftBobVec24 (v : ι ⊕ ι → ℂ) : (ι ⊕ Unit) ⊕ (ι ⊕ Unit) → ℂ :=
  fun i => ((readBobSum24 i).map v).getD 0

def liftBobMatrix24 (H : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    Matrix ((ι ⊕ Unit) ⊕ (ι ⊕ Unit)) ((ι ⊕ Unit) ⊕ (ι ⊕ Unit)) ℂ :=
  fun i j => match readBobSum24 i, readBobSum24 j with
    | some a, some b => H a b
    | _, _ => 0

theorem liftBob_rankOne24 (v : ι ⊕ ι → ℂ) :
    liftBobMatrix24 (rankOne v) = rankOne (liftBobVec24 v) := by
  ext i j
  cases i <;> cases j <;> rename_i a b <;> cases a <;> cases b <;>
    simp [liftBobMatrix24,liftBobVec24,readBobSum24,rankOne]

theorem liftBob_product24 (a b : ℂ) (v : ι → ℂ) :
    liftBobVec24 (Sum.elim (fun i => a * v i) (fun i => b * v i)) =
      Sum.elim (fun i => a * Sum.elim v 0 i) (fun i => b * Sum.elim v 0 i) := by
  funext i
  cases i <;> rename_i j <;> cases j <;> simp [liftBobVec24,readBobSum24]

theorem liftBob_sum24 {κ : Type*} (t : Finset κ) (H : κ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    liftBobMatrix24 (∑ k ∈ t, H k) = ∑ k ∈ t, liftBobMatrix24 (H k) := by
  ext i j
  cases i <;> cases j <;> rename_i a b <;> cases a <;> cases b <;>
    simp [liftBobMatrix24,readBobSum24,Matrix.sum_apply]

theorem psd_liftBob_compress_eq24
    (A : Matrix ((ι ⊕ Unit) ⊕ (ι ⊕ Unit)) ((ι ⊕ Unit) ⊕ (ι ⊕ Unit)) ℂ)
    (hp : A.PosSemidef)
    (hl : A *ᵥ Pi.single (Sum.inl (Sum.inr ())) 1 = 0)
    (hr : A *ᵥ Pi.single (Sum.inr (Sum.inr ())) 1 = 0) :
    (A.submatrix keepBobSum24 keepBobSum24).PosSemidef ∧
    A = liftBobMatrix24 (A.submatrix keepBobSum24 keepBobSum24) := by
  refine ⟨hp.submatrix _,?_⟩
  have hz (i j) (hj : readBobSum24 j = (none : Option (ι ⊕ ι))) : A i j = 0 := by
    have hk : A *ᵥ Pi.single j 1 = 0 := by
      cases j <;> rename_i o <;> cases o <;> simp [readBobSum24] at hj
      · rename_i u
        cases u
        exact hl
      · rename_i u
        cases u
        exact hr
    simpa using congrFun hk i
  have hz' (i j) (hi : readBobSum24 i = (none : Option (ι ⊕ ι))) : A i j = 0 := by
    have hh : Aᴴ = A := hp.isHermitian.eq
    rw [← hh, Matrix.conjTranspose_apply, hz j i hi, star_zero]
  ext i j
  cases hi : readBobSum24 i with
  | none => simpa [liftBobMatrix24,hi] using hz' i j hi
  | some x =>
    cases hj : readBobSum24 j with
    | none => simpa [liftBobMatrix24,hi,hj] using hz i j hj
    | some y =>
      have hk (k : (ι ⊕ Unit) ⊕ (ι ⊕ Unit)) (a : ι ⊕ ι)
          (h : readBobSum24 k = some a) : k = keepBobSum24 a := by
        cases k <;> rename_i k <;> cases k <;> simp [readBobSum24] at h <;>
          subst a <;> rfl
      simp [liftBobMatrix24,hi,hj,Matrix.submatrix,← hk i x hi,← hk j y hj]


theorem ppt_liftBob_product_decomposition24 {κ : Type*} [Fintype κ]
    (A : Matrix ((ι ⊕ Unit) ⊕ (ι ⊕ Unit)) ((ι ⊕ Unit) ⊕ (ι ⊕ Unit)) ℂ)
    (hp : A.PosSemidef)
    (hl : A *ᵥ Pi.single (Sum.inl (Sum.inr ())) 1 = 0)
    (hr : A *ᵥ Pi.single (Sum.inr (Sum.inr ())) 1 = 0)
    (a b : κ → ℂ) (v : κ → ι → ℂ)
    (h : A.submatrix keepBobSum24 keepBobSum24 =
      ∑ k, rankOne (Sum.elim (fun i => a k * v k i) (fun i => b k * v k i))) :
    A = ∑ k, rankOne (Sum.elim (fun i => a k * Sum.elim (v k) 0 i)
      (fun i => b k * Sum.elim (v k) 0 i)) := by
  rw [(psd_liftBob_compress_eq24 A hp hl hr).2,h,liftBob_sum24]
  simp_rw [liftBob_rankOne24,liftBob_product24]

#print axioms ppt_liftBob_product_decomposition24
#print axioms psd_liftBob_compress_eq24
#print axioms liftBob_product24

theorem liftBob_rank24 (H : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    (liftBobMatrix24 H).rank = H.rank := by
  let E : Matrix ((ι ⊕ Unit) ⊕ (ι ⊕ Unit)) (ι ⊕ ι) ℂ :=
    fun i j => if readBobSum24 i = some j then 1 else 0
  have hkeep (i : ι ⊕ ι) : readBobSum24 (keepBobSum24 i) = some i := by
    cases i <;> rfl
  have h₁ (i j) : (E*H) i j = match readBobSum24 i with
      | some a => H a j
      | none => 0 := by
    cases h : readBobSum24 i with
    | none => simp [Matrix.mul_apply,E,h]
    | some a => simp [Matrix.mul_apply,E,h]
  have h2 : liftBobMatrix24 H = E*H*Eᴴ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply,h₁,E]
    cases hi : readBobSum24 i <;> cases hj : readBobSum24 j <;>
      simp [liftBobMatrix24,hi,hj]
  have h3 : Eᴴ*E=1 := by
    ext i j
    rw [Matrix.mul_apply]
    have hz (k) (hk : k ≠ keepBobSum24 i) : readBobSum24 k ≠ some i := by
      intro he
      apply hk
      cases k <;> rename_i k <;> cases k <;> simp [readBobSum24] at he <;>
        subst i <;> rfl
    rw [Finset.sum_eq_single (keepBobSum24 i)]
    · simp [E,hkeep,Matrix.conjTranspose_apply,Matrix.one_apply]
    · intro k _ hk
      simp [E,Matrix.conjTranspose_apply,hz k hk]
    · simp
  have h4 : H = Eᴴ * liftBobMatrix24 H * E := by
    simp only [h2,← Matrix.mul_assoc,h3,Matrix.one_mul]
    rw [Matrix.mul_assoc H Eᴴ E,h3,Matrix.mul_one]
  apply le_antisymm
  · rw [h2]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have h := (Matrix.rank_mul_le_left (Eᴴ * liftBobMatrix24 H) E).trans
      (Matrix.rank_mul_le_right Eᴴ (liftBobMatrix24 H))
    rwa [← h4] at h

#print axioms liftBob_rank24
#print axioms ppt_bob_unitary_local_kernel24
end ChenDokovic

namespace ChenDokovic
open scoped Matrix ComplexOrder
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem AliceProductCone_bobLift24 (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (hM : AliceProductCone24 M) : AliceProductCone24 (liftBobMatrix24 M) := by
  induction hM with
  | zero =>
    have h : liftBobMatrix24 (0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) = 0 := by
      ext i j
      cases i <;> cases j <;> rename_i a b <;> cases a <;> cases b <;>
        simp [liftBobMatrix24,readBobSum24]
    rw [h]
    exact AliceProductCone24.zero
  | add_ray M a b v t ht h ih =>
    have hsum (P : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
        liftBobMatrix24 (M+t • P) = liftBobMatrix24 M + t • liftBobMatrix24 P := by
      ext i j
      cases i <;> cases j <;> rename_i x y <;> cases x <;> cases y <;>
        simp [liftBobMatrix24,readBobSum24]
    rw [hsum,liftBob_rankOne24]
    have hv : liftBobVec24 (aliceProductVec24 a b v) =
        aliceProductVec24 a b (Sum.elim v 0) := liftBob_product24 a b v
    rw [hv]
    exact AliceProductCone24.add_ray _ a b _ t ht ih

theorem Bob_congruence_rankOne24
    (T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (v : ι ⊕ ι → ℂ) :
    T * rankOne v * Tᴴ = rankOne (T *ᵥ v) := by
  change T * Matrix.vecMulVec v (star v) * Tᴴ =
    Matrix.vecMulVec (T *ᵥ v) (star (T *ᵥ v))
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec]

theorem AliceProductCone_bobCongruence24 (U : Matrix ι ι ℂ)
    (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (hM : AliceProductCone24 M) :
    AliceProductCone24 (bobUnitaryBlock24 U * M * (bobUnitaryBlock24 U)ᴴ) := by
  induction hM with
  | zero =>
    simpa using (AliceProductCone24.zero (ι := ι))
  | add_ray M a b v t ht h ih =>
    have hv : bobUnitaryBlock24 U *ᵥ aliceProductVec24 a b v =
        aliceProductVec24 a b (U *ᵥ v) := by
      ext i
      have hscale (q : ℂ) (j : ι) :
          (U *ᵥ fun i => q*v i) j = q * (U *ᵥ v) j := by
        change (U *ᵥ (q • v)) j = (q • (U *ᵥ v)) j
        rw [Matrix.mulVec_smul]
      cases i <;> simp [bobUnitaryBlock24,aliceProductVec24,Matrix.fromBlocks_mulVec,
        Function.comp_def,hscale]
    rw [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,Bob_congruence_rankOne24,hv]
    exact AliceProductCone24.add_ray _ a b _ t ht ih

#print axioms AliceProductCone_bobCongruence24
#print axioms AliceProductCone_bobLift24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix ComplexOrder
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ppt_singular_bottom_from_smaller24
    (A C D : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ)
    (hp : (Matrix.fromBlocks A Cᴴ C D).PosSemidef)
    (hpt : (Matrix.fromBlocks A C Cᴴ D).PosSemidef)
    (v : ι ⊕ Unit → ℂ) (hv : UnitVector v) (hk : D *ᵥ v = 0)
    (lower : ∀ M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ,
      M.PosSemidef → (alicePTBlocks24 M).PosSemidef → AliceProductCone24 M) :
    AliceProductCone24 (Matrix.fromBlocks A Cᴴ C D) := by
  obtain ⟨w,hs,hst,hTv,hCv,hCtv⟩ := ppt_product_kernel_reduction24 A C D hp hpt v hk
  let T := A-rankOne w
  obtain ⟨U,hu,hu',hsu,hsut,_,_,hT0,hC0,hCt0,hD0⟩ :=
    ppt_bob_unitary_local_kernel24 T C D hs hst (Sum.inr ()) v hv hTv hCv hCtv hk
  let T' := Uᴴ*T*U
  let C' := Uᴴ*C*U
  let D' := Uᴴ*D*U
  let S := Matrix.fromBlocks T' C'ᴴ C' D'
  let P := Matrix.fromBlocks T' C' C'ᴴ D'
  have hl : S *ᵥ Pi.single (Sum.inl (Sum.inr ())) 1 = 0 := by
    have ee : (Pi.single (Sum.inl (Sum.inr ())) (1:ℂ) : (ι ⊕ Unit) ⊕ (ι ⊕ Unit) → ℂ) =
        Sum.elim (Pi.single (Sum.inr ()) 1) 0 := by
      funext i
      cases i <;> simp [Pi.single_apply]
    rw [ee]
    ext i
    simp only [S,Matrix.fromBlocks_mulVec,Function.comp_def,Sum.elim_inl,Sum.elim_inr,
      Matrix.mulVec_zero,add_zero,← Pi.zero_def]
    cases i
    · exact congrFun hT0 _
    · exact congrFun hC0 _
  have hr : S *ᵥ Pi.single (Sum.inr (Sum.inr ())) 1 = 0 := by
    have ee : (Pi.single (Sum.inr (Sum.inr ())) (1:ℂ) : (ι ⊕ Unit) ⊕ (ι ⊕ Unit) → ℂ) =
        Sum.elim (0 : ι ⊕ Unit → ℂ) (Pi.single (Sum.inr ()) (1:ℂ)) := by
      funext i
      cases i <;> simp [Pi.single_apply]
    rw [ee]
    ext i
    simp only [S,Matrix.fromBlocks_mulVec,Function.comp_def,Sum.elim_inl,Sum.elim_inr,
      Matrix.mulVec_zero,zero_add,← Pi.zero_def]
    cases i
    · exact congrFun hCt0 _
    · exact congrFun hD0 _
  obtain ⟨hsp,heq⟩ := psd_liftBob_compress_eq24 S hsu hl hr
  have hst' : alicePTBlocks24 (S.submatrix keepBobSum24 keepBobSum24) =
      P.submatrix keepBobSum24 keepBobSum24 := by
    ext i j
    cases i <;> cases j <;> rfl
  have hlow := lower _ hsp (hst' ▸ (hsut.submatrix keepBobSum24))
  have hS : AliceProductCone24 S := by
    rw [heq]
    exact AliceProductCone_bobLift24 _ hlow
  have hfilter : S = (bobUnitaryBlock24 U)ᴴ * Matrix.fromBlocks T Cᴴ C D * bobUnitaryBlock24 U := by
    rw [bobUnitaryBlock_congruence24]
    simp [S,T',C',D',Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hI : bobUnitaryBlock24 U * (bobUnitaryBlock24 U)ᴴ = 1 := by
    rw [bobUnitaryBlock_conj24]
    simp [bobUnitaryBlock24,Matrix.fromBlocks_multiply,hu',Matrix.fromBlocks_one]
  have hback : AliceProductCone24 (Matrix.fromBlocks T Cᴴ C D) := by
    have H := AliceProductCone_bobCongruence24 U S hS
    rw [hfilter,← Matrix.mul_assoc,← Matrix.mul_assoc,hI,one_mul,Matrix.mul_assoc,hI,Matrix.mul_one] at H
    exact H
  have he : Matrix.fromBlocks T Cᴴ C D + (1:ℝ) • rankOne (aliceProductVec24 1 0 w) =
      Matrix.fromBlocks A Cᴴ C D := by
    ext i j
    cases i <;> cases j <;> simp [T,aliceProductVec24,rankOne,Matrix.sub_apply]
  rw [← he]
  exact AliceProductCone24.add_ray _ 1 0 w 1 zero_le_one hback

#print axioms ppt_singular_bottom_from_smaller24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix ComplexOrder
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem singular_matrix_unitVec_kernel24 (D : Matrix ι ι ℂ)
    (hd : ¬ IsUnit D.det) : ∃ v : ι → ℂ, UnitVector v ∧ D *ᵥ v = 0 := by
  have hdet : D.det = 0 := by simpa [isUnit_iff_ne_zero] using hd
  obtain ⟨x,hx,hDx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let n : ℝ := ∑ i, Complex.normSq (x i)
  have hn : 0 < n := by
    have hnonneg : 0 ≤ n := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    refine lt_of_le_of_ne hnonneg ?_
    intro hh
    apply hx
    funext i
    have z : Complex.normSq (x i) = 0 := by
      have hle : Complex.normSq (x i) ≤ n :=
        Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
      exact le_antisymm (hh ▸ hle) (Complex.normSq_nonneg _)
    exact Complex.normSq_eq_zero.mp z
  let q : ℂ := ((Real.sqrt n)⁻¹ : ℝ)
  refine ⟨q • x,?_,by rw [Matrix.mulVec_smul,hDx,smul_zero]⟩
  have hq : Complex.normSq q = n⁻¹ := by
    dsimp [q]
    rw [Complex.normSq_ofReal,← pow_two,inv_pow,Real.sq_sqrt hn.le]
  unfold UnitVector
  simp_rw [Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,hq,← Finset.mul_sum]
  change n⁻¹*n=1
  exact inv_mul_cancel₀ hn.ne'

theorem ppt_singular_det_bottom_from_smaller24
    (A C D : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ)
    (hp : (Matrix.fromBlocks A Cᴴ C D).PosSemidef)
    (hpt : (Matrix.fromBlocks A C Cᴴ D).PosSemidef)
    (hd : ¬ IsUnit D.det)
    (lower : ∀ M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ,
      M.PosSemidef → (alicePTBlocks24 M).PosSemidef → AliceProductCone24 M) :
    AliceProductCone24 (Matrix.fromBlocks A Cᴴ C D) := by
  obtain ⟨v,hv,hk⟩ := singular_matrix_unitVec_kernel24 D hd
  exact ppt_singular_bottom_from_smaller24 A C D hp hpt v hv hk lower

#print axioms ppt_singular_det_bottom_from_smaller24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix ComplexOrder
section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem AliceProductCone_bobReindex24 (e : κ → ι) (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (h : AliceProductCone24 M) :
    AliceProductCone24 (M.submatrix (Sum.map e e) (Sum.map e e)) := by
  induction h with
  | zero => simp; exact AliceProductCone24.zero
  | add_ray M a b v t ht h ih =>
    have he : (M+t • rankOne (aliceProductVec24 a b v)).submatrix (Sum.map e e) (Sum.map e e) =
        M.submatrix (Sum.map e e) (Sum.map e e) + t • rankOne (aliceProductVec24 a b (v ∘ e)) := by
      ext i j
      cases i <;> cases j <;> rfl
    rw [he]
    exact AliceProductCone24.add_ray _ a b _ t ht ih

theorem alicePTBlocks_bobReindex24 (e : κ → ι) (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    alicePTBlocks24 (M.submatrix (Sum.map e e) (Sum.map e e)) =
      (alicePTBlocks24 M).submatrix (Sum.map e e) (Sum.map e e) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem AliceProductCone_partialTranspose24 (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (h : AliceProductCone24 M) : AliceProductCone24 (alicePTBlocks24 M) := by
  induction h with
  | zero =>
    have h0 : alicePTBlocks24 (0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) = 0 := by
      ext i j
      cases i <;> cases j <;> rfl
    rw [h0]
    exact AliceProductCone24.zero
  | add_ray M a b v t ht h ih =>
    have he : alicePTBlocks24 (M + t • rankOne (aliceProductVec24 a b v)) =
        alicePTBlocks24 M + t • alicePTBlocks24 (rankOne (aliceProductVec24 a b v)) := by
      ext i j
      cases i <;> cases j <;> rfl
    rw [he,alicePTBlocks_product24]
    exact AliceProductCone24.add_ray _ _ _ _ _ ht ih

theorem AliceProductCone_aliceSwap24 (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (h : AliceProductCone24 M) : AliceProductCone24 (M.submatrix Sum.swap Sum.swap) := by
  induction h with
  | zero => simp; exact AliceProductCone24.zero
  | add_ray M a b v t ht h ih =>
    have he : (M+t • rankOne (aliceProductVec24 a b v)).submatrix Sum.swap Sum.swap =
        M.submatrix Sum.swap Sum.swap + t • rankOne (aliceProductVec24 b a v) := by
      ext i j
      cases i <;> cases j <;> rfl
    rw [he]
    exact AliceProductCone24.add_ray _ b a _ t ht ih

theorem ppt_separability_bobEquiv24 (e : κ ≃ ι)
    (smaller : ∀ M : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ,
      M.PosSemidef → (alicePTBlocks24 M).PosSemidef → AliceProductCone24 M)
    (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (hp : M.PosSemidef) (hpt : (alicePTBlocks24 M).PosSemidef) : AliceProductCone24 M := by
  have h := smaller (M.submatrix (Sum.map e e) (Sum.map e e))
    (hp.submatrix _) (by rw [alicePTBlocks_bobReindex24]; exact hpt.submatrix _)
  have h' := AliceProductCone_bobReindex24 e.symm _ h
  have he : ((M.submatrix (Sum.map e e) (Sum.map e e)).submatrix
      (Sum.map e.symm e.symm) (Sum.map e.symm e.symm)) = M := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.submatrix]
  rwa [he] at h'

#print axioms ppt_separability_bobEquiv24
end
end ChenDokovic









namespace ChenDokovic
open Set Topology unitInterval

theorem circleExp_covering24 : IsCoveringMap Circle.exp := by
  intro x
  obtain ⟨e,he,h⟩ := isLocalHomeomorph_circleExp (Complex.arg (x : ℂ))
  have hx : x ∈ e.target := by
    have hx := e.map_source he
    rw [← h,Circle.exp_arg] at hx
    exact hx
  let U := e.target
  let V := Circle.exp ⁻¹' U
  have hU : IsOpen U := e.open_target
  have hV : IsOpen V := hU.preimage Circle.exp.continuous
  let p : V → U := fun t => ⟨Circle.exp t.val,t.property⟩
  let b : U → ℝ := fun s => e.symm s.val
  have hb : Continuous b := continuousOn_iff_continuous_restrict.mp e.continuousOn_invFun
  have hpb (u : U) : Circle.exp (b u) = u.val := by
    change Circle.exp (e.symm u.val) = u.val
    rw [h,e.right_inv u.property]
  have heq (t : V) : Circle.exp t.val = Circle.exp (b (p t)) := (hpb (p t)).symm
  choose k hk using fun t : V => Circle.exp_eq_exp.mp (heq t)
  let F : V → U × ℤ := fun t => (p t,k t)
  let G : U × ℤ → V := fun t =>
    ⟨b t.1 + (t.2 : ℝ)*(2*Real.pi), by
      change Circle.exp (b t.1 + (t.2 : ℝ)*(2*Real.pi)) ∈ U
      rw [Circle.exp_add,Circle.exp_int_mul_two_pi,mul_one,hpb]
      exact t.1.property⟩
  have hpG (u : U × ℤ) : p (G u) = u.1 := by
    apply Subtype.ext
    change Circle.exp (b u.1 + (u.2 : ℝ)*(2*Real.pi)) = u.1.val
    rw [Circle.exp_add,Circle.exp_int_mul_two_pi,mul_one,hpb]
  have hl (t : V) : G (F t) = t := Subtype.ext (hk t).symm
  have hr (u : U × ℤ) : F (G u) = u := by
    have hq := hk (G u)
    change b u.1 + (u.2 : ℝ)*(2*Real.pi) = b (p (G u)) + (k (G u) : ℝ)*(2*Real.pi) at hq
    rw [hpG] at hq
    have hk' : k (G u) = u.2 := by
      have hp0 : (2*Real.pi : ℝ) ≠ 0 := by positivity
      have hz : (k (G u) : ℝ) = u.2 := (mul_right_cancel₀ hp0 (add_left_cancel hq)).symm
      exact_mod_cast hz
    exact Prod.ext (hpG u) hk'
  have hcp : Continuous p := (Circle.exp.continuous.comp continuous_subtype_val).subtype_mk _
  have hck : Continuous k := by
    apply Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr
    have hq : (fun t : V => (k t : ℝ)) = fun t => (t.val-b (p t))/(2*Real.pi) := by
      funext t
      have hh := hk t
      apply (eq_div_iff (by positivity : (2*Real.pi : ℝ) ≠ 0)).mpr
      linarith
    rw [show ((↑) : ℤ → ℝ) ∘ k = _ from hq]
    exact (continuous_subtype_val.sub (hb.comp hcp)).div_const _
  have hcG : Continuous G := by
    apply Continuous.subtype_mk
    exact (hb.comp continuous_fst).add
      ((Int.isClosedEmbedding_coe_real.continuous.comp continuous_snd).mul continuous_const)
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage
    (show IsEvenlyCovered Circle.exp x ℤ from ⟨inferInstance,U,hx,hU,hV,
      {toFun:=F,invFun:=G,left_inv:=hl,right_inv:=hr,
       continuous_toFun:=hcp.prodMk hck,continuous_invFun:=hcG},fun _ => rfl⟩)


theorem circle_loop_cannot_contract_full_turn24
    (H : C(I × I, Circle)) (c₀ c₁ : Circle)
    (h0 : ∀ t : I, H (0,t) = c₀)
    (hend : ∀ s : I, H (s,0) = H (s,1))
    (h1 : ∀ t : I, H (1,t) = c₁ * Circle.exp ((2*Real.pi) * (t : ℝ))) :
    False := by
  let cov := circleExp_covering24
  let p0 := Complex.arg (c₀ : ℂ)
  let f : C(I,ℝ) := ContinuousMap.const I p0
  have hf (t : I) : H (0,t) = Circle.exp (f t) := by
    rw [h0]
    exact (Circle.exp_arg c₀).symm
  let F := cov.liftHomotopy H f hf
  have hF (s t : I) : Circle.exp (F (s,t)) = H (s,t) :=
    congrFun (cov.liftHomotopy_lifts H f hf) (s,t)
  let d (s : I) := F (s,1)-F (s,0)
  have hc : Continuous d := (F.continuous.comp (continuous_id.prodMk continuous_const)).sub
    (F.continuous.comp (continuous_id.prodMk continuous_const))
  have he (s : I) : Circle.exp (d s) = 1 := by
    dsimp [d]
    rw [Circle.exp_sub,hF,hF,hend]
    simp
  have hconst := cov.const_of_comp hc (fun a b => (he a).trans (he b).symm) 1 0
  have hz : d 0 = 0 := by
    dsimp [d]
    rw [cov.liftHomotopy_zero H f hf,cov.liftHomotopy_zero H f hf]
    simp [f]
  have hw : d 1 = 0 := hconst.trans hz
  let G (t : I) := F (1,0)+(2*Real.pi)*(t : ℝ)
  have hGc : Continuous G := continuous_const.add (continuous_const.mul continuous_subtype_val)
  have hF1 : Continuous (fun t : I => F (1,t)) :=
    F.continuous.comp (continuous_const.prodMk continuous_id)
  have hGH : Circle.exp ∘ G = Circle.exp ∘ (fun t : I => F (1,t)) := by
    funext t
    change Circle.exp (F (1,0)+(2*Real.pi)*(t : ℝ)) = Circle.exp (F (1,t))
    rw [Circle.exp_add,hF,hF,h1,h1]
    simp
  have hG0 : G 0 = F (1,0) := by simp [G]
  have hGl := cov.eq_of_comp_eq hGc hF1 hGH 0 hG0
  have hep := congrFun hGl 1
  change F (1,0)+(2*Real.pi)*(1:ℝ) = F (1,1) at hep
  change F (1,1)-F (1,0) = 0 at hw
  have hpi := Real.pi_pos
  linarith


set_option maxHeartbeats 600000 in
theorem continuous_phase_one_has_projective_zero24
    (F : ℂ → ℂ → ℂ) (hF : Continuous (Function.uncurry F))
    (hphase : ∀ t a b : ℂ, F (t*a) (t*b) = (t^2 * star t) * F a b) :
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ F a b = 0 := by
  by_contra! hn
  let u (t : I) := Circle.exp ((2*Real.pi)*(t : ℝ))
  have hu : Continuous u := Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)
  let a (x : I × I) : ℂ := ((x.1 : ℝ) : ℂ) * (u x.2 : ℂ)
  let b (x : I × I) : ℂ := 1 - ((x.1 : ℝ) : ℂ)
  let g (x : I × I) := F (a x) (b x)
  have ha : Continuous a := by
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (hu.comp continuous_snd))
  have hb : Continuous b := continuous_const.sub
    (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))
  have hg : Continuous g := hF.comp (ha.prodMk hb)
  have hnb (x : I × I) : g x ≠ 0 := by
    apply hn
    by_cases hx : (x.1 : ℝ) = 0
    · right
      simp [b,hx]
    · left
      exact mul_ne_zero (by exact_mod_cast hx) (u x.2).coe_ne_zero
  have hz (z : ℂ) (hz : z ≠ 0) : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr hz)
  let H : C(I × I,Circle) :=
    ⟨fun x => ⟨g x / (‖g x‖ : ℂ),mem_sphere_zero_iff_norm.mpr (hz _ (hnb x))⟩,
     (hg.div (Complex.continuous_ofReal.comp hg.norm) (fun x => by
        change (‖g x‖ : ℂ) ≠ 0
        exact_mod_cast norm_ne_zero_iff.mpr (hnb x))).subtype_mk _⟩
  let c₀ : Circle := H (0,0)
  let c₁ : Circle := ⟨F 1 0 / (‖F 1 0‖ : ℂ),mem_sphere_zero_iff_norm.mpr (hz _ (hn 1 0 (by simp)))⟩
  apply circle_loop_cannot_contract_full_turn24 H c₀ c₁
  · intro t
    apply Circle.ext
    change g (0,t)/(‖g (0,t)‖:ℂ) = g (0,0)/(‖g (0,0)‖:ℂ)
    simp [g,a,b]
  · intro s
    apply Circle.ext
    change g (s,0)/(‖g (s,0)‖:ℂ) = g (s,1)/(‖g (s,1)‖:ℂ)
    simp [g,a,b,u]
  · intro t
    have ht : g (1,t) = (u t : ℂ) * F 1 0 := by
      have hh := hphase (u t : ℂ) 1 0
      have he : (u t : ℂ) * star (u t : ℂ) = 1 := by
        change (u t : ℂ) * starRingEnd ℂ (u t : ℂ) = 1
        rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Circle.norm_coe]
        simp
      rw [pow_two,mul_assoc (u t : ℂ) (u t : ℂ) (star (u t : ℂ)),he,mul_one] at hh
      simpa [g,a,b] using hh
    apply Circle.ext
    change g (1,t)/(‖g (1,t)‖:ℂ) =
      (F 1 0/(‖F 1 0‖:ℂ)) * (u t : ℂ)
    rw [ht,norm_mul,Circle.norm_coe,one_mul]
    ring

#print axioms continuous_phase_one_has_projective_zero24
#print axioms circle_loop_cannot_contract_full_turn24
#print axioms circleExp_covering24
open scoped Matrix ComplexOrder BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def fixedAliceRayMap24 (a b : ℂ) : (ι → ℂ) →ₗ[ℂ] (ι ⊕ ι → ℂ) where
  toFun v := Sum.elim (fun i => a*v i) (fun i => b*v i)
  map_add' x y := by funext i; cases i <;> simp [mul_add]
  map_smul' t x := by funext i; cases i <;> simp [mul_left_comm,smul_eq_mul]

theorem ppt_compatible_product_ray_high_rank24
    (M P : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (hr : 3 * Fintype.card ι < M.rank + P.rank)
    (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ v : ι → ℂ, v ≠ 0 ∧
      fixedAliceRayMap24 a b v ≠ 0 ∧ fixedAliceRayMap24 (star a) (star b) v ≠ 0 ∧
      (∃ x, M *ᵥ x = fixedAliceRayMap24 a b v) ∧
      (∃ y, P *ᵥ y = fixedAliceRayMap24 (star a) (star b) v) := by
  classical
  let R := LinearMap.range M.mulVecLin
  let S := LinearMap.range P.mulVecLin
  let L := (R.mkQ.comp (fixedAliceRayMap24 a b)).prod
    (S.mkQ.comp (fixedAliceRayMap24 (star a) (star b)))
  have hR := R.finrank_quotient_add_finrank
  have hS := S.finrank_quotient_add_finrank
  have hdim : Module.finrank ℂ ((ι ⊕ ι) → ℂ) = 2 * Fintype.card ι := by
    simp [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,two_mul]
  rw [hdim] at hR hS
  change Module.finrank ℂ ((ι ⊕ ι → ℂ) ⧸ R) + M.rank = _ at hR
  change Module.finrank ℂ ((ι ⊕ ι → ℂ) ⧸ S) + P.rank = _ at hS
  have hrange := Submodule.finrank_le (LinearMap.range L)
  rw [Module.finrank_prod] at hrange
  have hker := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_fintype_fun_eq_card] at hker
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker L) := by omega
  obtain ⟨w,hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  let v : ι → ℂ := w.val
  have hv : v ≠ 0 := fun he => hw (Subtype.ext he)
  have hwK : L v = 0 := w.property
  have hk1 : R.mkQ (fixedAliceRayMap24 a b v) = 0 := congrArg Prod.fst hwK
  have hk2 : S.mkQ (fixedAliceRayMap24 (star a) (star b) v) = 0 := congrArg Prod.snd hwK
  have hR1 : fixedAliceRayMap24 a b v ∈ R := by simpa using hk1
  have hS1 : fixedAliceRayMap24 (star a) (star b) v ∈ S := by simpa using hk2
  have hn (c d : ℂ) (h : c ≠ 0 ∨ d ≠ 0) : fixedAliceRayMap24 c d v ≠ 0 := by
    intro hz
    apply hv
    funext i
    rcases h with h|h
    · have hc : c*v i=0 := congrFun hz (Sum.inl i)
      exact (mul_eq_zero.mp hc).resolve_left h
    · have hd : d*v i=0 := congrFun hz (Sum.inr i)
      exact (mul_eq_zero.mp hd).resolve_left h
  exact ⟨v,hv,hn a b hab,hn _ _ (by simpa using hab),hR1,hS1⟩


theorem ppt_border45_exact_determinant24
    (M P : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ)
    (hM : M.rank = 4) (hP : P.rank = 5) :
    ∃ L : ℂ → ℂ → ((Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)),
      (∀ a b, LinearMap.det (L a b) = 0 ↔
        ∃ v : Fin 3 → ℂ, v ≠ 0 ∧
          (∃ x, M *ᵥ x = fixedAliceRayMap24 a b v) ∧
          (∃ y, P *ᵥ y = fixedAliceRayMap24 (star a) (star b) v)) ∧
      (∀ a b v i, L a b v (finSumFinEquiv (Sum.inl i : Fin 2 ⊕ Fin 1)) =
        a * L 1 0 v (finSumFinEquiv (Sum.inl i : Fin 2 ⊕ Fin 1)) +
          b * L 0 1 v (finSumFinEquiv (Sum.inl i : Fin 2 ⊕ Fin 1))) ∧
      (∀ a b v i, L a b v (finSumFinEquiv (Sum.inr i : Fin 2 ⊕ Fin 1)) =
        star a * L 1 0 v (finSumFinEquiv (Sum.inr i : Fin 2 ⊕ Fin 1)) +
          star b * L 0 1 v (finSumFinEquiv (Sum.inr i : Fin 2 ⊕ Fin 1))) := by
  classical
  let R := LinearMap.range M.mulVecLin
  let S := LinearMap.range P.mulVecLin
  have hR := R.finrank_quotient_add_finrank
  have hS := S.finrank_quotient_add_finrank
  change Module.finrank ℂ ((Fin 3 ⊕ Fin 3 → ℂ) ⧸ R) + M.rank = _ at hR
  change Module.finrank ℂ ((Fin 3 ⊕ Fin 3 → ℂ) ⧸ S) + P.rank = _ at hS
  simp [Module.finrank_fintype_fun_eq_card,hM,Fintype.card_sum] at hR
  simp [Module.finrank_fintype_fun_eq_card,hP,Fintype.card_sum] at hS
  let bR := Module.finBasisOfFinrankEq ℂ ((Fin 3 ⊕ Fin 3 → ℂ) ⧸ R)
    (show Module.finrank ℂ ((Fin 3 ⊕ Fin 3 → ℂ) ⧸ R) = 2 by omega)
  let bS := Module.finBasisOfFinrankEq ℂ ((Fin 3 ⊕ Fin 3 → ℂ) ⧸ S)
    (show Module.finrank ℂ ((Fin 3 ⊕ Fin 3 → ℂ) ⧸ S) = 1 by omega)
  let K : ((Fin 3 ⊕ Fin 3 → ℂ) ⧸ R) × ((Fin 3 ⊕ Fin 3 → ℂ) ⧸ S) →ₗ[ℂ]
      (Fin 3 → ℂ) :=
    { toFun x := (Sum.elim (fun i => bR.repr x.1 i) (fun i => bS.repr x.2 i)) ∘
        (finSumFinEquiv (m := 2) (n := 1)).symm
      map_add' x y := by
        funext i
        dsimp only [Function.comp_apply]
        cases hi : (finSumFinEquiv (m := 2) (n := 1)).symm i <;> simp [hi]
      map_smul' c x := by
        funext i
        dsimp only [Function.comp_apply]
        cases hi : (finSumFinEquiv (m := 2) (n := 1)).symm i <;> simp [hi,smul_eq_mul] }
  let L (a b : ℂ) := K.comp ((R.mkQ.comp (fixedAliceRayMap24 a b)).prod
    (S.mkQ.comp (fixedAliceRayMap24 (star a) (star b))))
  have hf (a b : ℂ) (v : Fin 3 → ℂ) :
      fixedAliceRayMap24 a b v = a • fixedAliceRayMap24 1 0 v +
        b • fixedAliceRayMap24 0 1 v := by
    funext i
    cases i <;> simp [fixedAliceRayMap24,smul_eq_mul]
  have hzero (a b : ℂ) (v : Fin 3 → ℂ) : L a b v = 0 ↔
      R.mkQ (fixedAliceRayMap24 a b v) = 0 ∧
      S.mkQ (fixedAliceRayMap24 (star a) (star b) v) = 0 := by
    change K (R.mkQ (fixedAliceRayMap24 a b v), S.mkQ (fixedAliceRayMap24 (star a) (star b) v)) = 0 ↔ _
    constructor
    · intro h
      constructor
      · apply bR.repr.injective
        apply Finsupp.ext
        intro i
        have z := congrFun h (finSumFinEquiv (Sum.inl i : Fin 2 ⊕ Fin 1))
        simpa [K] using z
      · apply bS.repr.injective
        apply Finsupp.ext
        intro i
        have z := congrFun h (finSumFinEquiv (Sum.inr i : Fin 2 ⊕ Fin 1))
        simpa [K] using z
    · rintro ⟨h₁,h₂⟩
      rw [h₁,h₂]
      exact K.map_zero
  refine ⟨L,?_,?_,?_⟩
  · intro a b
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
    constructor
    · intro hn
      obtain ⟨v,hv,hv0⟩ := (LinearMap.ker (L a b)).ne_bot_iff.mp hn
      have hh := (hzero a b v).mp (LinearMap.mem_ker.mp hv)
      have hR' : fixedAliceRayMap24 a b v ∈ R := by simpa using hh.1
      have hS' : fixedAliceRayMap24 (star a) (star b) v ∈ S := by simpa using hh.2
      exact ⟨v,hv0,hR',hS'⟩
    · rintro ⟨v,hv,hR',hS'⟩
      apply (LinearMap.ker (L a b)).ne_bot_iff.mpr
      refine ⟨v,LinearMap.mem_ker.mpr ((hzero a b v).mpr ⟨?_,?_⟩),hv⟩
      · have : fixedAliceRayMap24 a b v ∈ R := hR'
        simpa using this
      · have : fixedAliceRayMap24 (star a) (star b) v ∈ S := hS'
        simpa using this
  · intro a b v i
    simp [L,K,hf a b v,smul_eq_mul]
  · intro a b v i
    simp only [L,LinearMap.comp_apply,LinearMap.prod_apply,K,LinearMap.coe_mk,AddHom.coe_mk,
      Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]
    change bS.repr (S.mkQ (fixedAliceRayMap24 (star a) (star b) v)) i =
      star a * bS.repr (S.mkQ (fixedAliceRayMap24 (star 1) (star 0) v)) i +
      star b * bS.repr (S.mkQ (fixedAliceRayMap24 (star 0) (star 1) v)) i
    rw [hf (star a) (star b) v]
    simp [smul_eq_mul]


theorem ppt_border45_homogeneous_determinant24
    (L : ℂ → ℂ → ((Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)))
    (hR : ∀ a b v i, L a b v (finSumFinEquiv (Sum.inl i : Fin 2 ⊕ Fin 1)) =
        a * L 1 0 v (finSumFinEquiv (Sum.inl i : Fin 2 ⊕ Fin 1)) +
          b * L 0 1 v (finSumFinEquiv (Sum.inl i : Fin 2 ⊕ Fin 1)))
    (hS : ∀ a b v i, L a b v (finSumFinEquiv (Sum.inr i : Fin 2 ⊕ Fin 1)) =
        star a * L 1 0 v (finSumFinEquiv (Sum.inr i : Fin 2 ⊕ Fin 1)) +
          star b * L 0 1 v (finSumFinEquiv (Sum.inr i : Fin 2 ⊕ Fin 1)))
    (t a b : ℂ) :
    LinearMap.det (L (t*a) (t*b)) = (t^2 * star t) * LinearMap.det (L a b) := by
  let r : Fin 3 → ℂ := Sum.elim (fun _ : Fin 2 => t) (fun _ : Fin 1 => star t) ∘ (finSumFinEquiv (m := 2) (n := 1)).symm
  have hmat : (L (t*a) (t*b)).toMatrix' = Matrix.diagonal r * (L a b).toMatrix' := by
    ext i j
    rw [Matrix.diagonal_mul]
    obtain ⟨u, rfl⟩ := (finSumFinEquiv (m := 2) (n := 1)).surjective i
    cases u with
    | inl u =>
      simp only [LinearMap.toMatrix'_apply,r,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl]
      rw [hR (t*a) (t*b),hR a b]
      ring
    | inr u =>
      simp only [LinearMap.toMatrix'_apply,r,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]
      rw [hS (t*a) (t*b),hS a b]
      simp only [star_mul]
      ring
  rw [← LinearMap.det_toMatrix' (L (t*a) (t*b)),hmat,Matrix.det_mul,Matrix.det_diagonal,
    LinearMap.det_toMatrix']
  rw [Fin.prod_univ_three]
  change (t*t*star t) * LinearMap.det (L a b) = _
  ring

#print axioms ppt_border45_homogeneous_determinant24
#print axioms ppt_border45_exact_determinant24
#print axioms ppt_compatible_product_ray_high_rank24

theorem ppt_border45_exists_compatible_ray24
    (M P : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ)
    (hM : M.rank = 4) (hP : P.rank = 5) :
    ∃ (a b : ℂ) (v : Fin 3 → ℂ), (a ≠ 0 ∨ b ≠ 0) ∧ v ≠ 0 ∧
      (∃ x, M *ᵥ x = fixedAliceRayMap24 a b v) ∧
      (∃ y, P *ᵥ y = fixedAliceRayMap24 (star a) (star b) v) := by
  obtain ⟨L,hdet,hR,hS⟩ := ppt_border45_exact_determinant24 M P hM hP
  let F (a b : ℂ) := LinearMap.det (L a b)
  have hc : Continuous (Function.uncurry F) := by
    have hm : Continuous (fun p : ℂ × ℂ => (L p.1 p.2).toMatrix') := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      obtain ⟨u,rfl⟩ := (finSumFinEquiv (m := 2) (n := 1)).surjective i
      cases u with
      | inl i =>
        simp only [LinearMap.toMatrix'_apply]
        have he : (fun p : ℂ × ℂ => L p.1 p.2 (Pi.single j 1)
            (finSumFinEquiv (Sum.inl i : Fin 2 ⊕ Fin 1))) =
          (fun p : ℂ × ℂ => p.1 * L 1 0 (Pi.single j 1)
              (finSumFinEquiv (Sum.inl i : Fin 2 ⊕ Fin 1)) +
            p.2 * L 0 1 (Pi.single j 1) (finSumFinEquiv (Sum.inl i : Fin 2 ⊕ Fin 1))) :=
          funext fun p => hR p.1 p.2 (Pi.single j 1) i
        simp_rw [← Pi.single_apply]
        rw [he]
        exact (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)
      | inr i =>
        simp only [LinearMap.toMatrix'_apply]
        have he : (fun p : ℂ × ℂ => L p.1 p.2 (Pi.single j 1)
            (finSumFinEquiv (Sum.inr i : Fin 2 ⊕ Fin 1))) =
          (fun p : ℂ × ℂ => star p.1 * L 1 0 (Pi.single j 1)
              (finSumFinEquiv (Sum.inr i : Fin 2 ⊕ Fin 1)) +
            star p.2 * L 0 1 (Pi.single j 1) (finSumFinEquiv (Sum.inr i : Fin 2 ⊕ Fin 1))) :=
          funext fun p => hS p.1 p.2 (Pi.single j 1) i
        simp_rw [← Pi.single_apply]
        rw [he]
        exact ((continuous_star.comp continuous_fst).mul continuous_const).add
          ((continuous_star.comp continuous_snd).mul continuous_const)
    simpa only [Function.uncurry,F,Function.comp_def,LinearMap.det_toMatrix'] using
      hm.matrix_det
  obtain ⟨a,b,hn,hz⟩ := continuous_phase_one_has_projective_zero24 F hc
    (ppt_border45_homogeneous_determinant24 L hR hS)
  obtain ⟨v,hv,hx,hy⟩ := (hdet a b).mp hz
  exact ⟨a,b,v,hn,hv,hx,hy⟩

#print axioms ppt_border45_exists_compatible_ray24
end ChenDokovic









namespace ChenDokovic
open scoped Matrix ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pptCanonical_normal24 (B : Matrix ι ι ℂ)
    (hp : (Matrix.fromBlocks (Bᴴ * B) B Bᴴ (1 : Matrix ι ι ℂ)).PosSemidef) :
    Bᴴ * B = B * Bᴴ := by
  letI : Invertible (1 : Matrix ι ι ℂ) := invertibleOne
  have h := (Matrix.PosDef.fromBlocks₂₂ (Bᴴ * B) B
    (Matrix.PosDef.one : (1 : Matrix ι ι ℂ).PosDef)).mp hp
  have hps : (Bᴴ * B - B * Bᴴ).PosSemidef := by simpa using h
  have ht : (Bᴴ * B - B * Bᴴ).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm Bᴴ B, sub_self]
  exact sub_eq_zero.mp (hps.trace_eq_zero_iff.mp ht)


theorem pptCanonical_product_ray24 (B : Matrix ι ι ℂ)
    (v : ι → ℂ) (hv : v ≠ 0) (z : ℂ)
    (hB : B *ᵥ v = fun i => z * v i)
    (hBt : Bᴴ *ᵥ v = fun i => star z * v i) :
    let A := Matrix.fromBlocks (Bᴴ*B) Bᴴ B (1 : Matrix ι ι ℂ)
    let T := Matrix.fromBlocks (Bᴴ*B) B Bᴴ (1 : Matrix ι ι ℂ)
    let w := Sum.elim (fun i => star z * v i) v
    let wc := Sum.elim (fun i => z * v i) v
    w ≠ 0 ∧ wc ≠ 0 ∧
      (∃ x, A *ᵥ x = w) ∧ (∃ x, T *ᵥ x = wc) := by
  dsimp
  have hnon (a : ℂ) : Sum.elim (fun i => a * v i) v ≠ 0 := by
    intro he
    apply hv
    funext i
    exact congrFun he (Sum.inr i)
  refine ⟨hnon _,hnon _,⟨Sum.elim 0 v,?_⟩,⟨Sum.elim 0 v,?_⟩⟩
  · funext i
    cases i with
    | inl i => simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using (congrFun hBt i)
    | inr i => simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  · funext i
    cases i with
    | inl i => simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using (congrFun hB i)
    | inr i => simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]


theorem normalMatrix_conjugate_eigen24 (B : Matrix ι ι ℂ)
    (hn : Bᴴ*B = B*Bᴴ) (v : ι → ℂ) (z : ℂ) (he : B *ᵥ v = z • v) :
    Bᴴ *ᵥ v = star z • v := by
  let S := B - z • (1 : Matrix ι ι ℂ)
  have hs : S *ᵥ v = 0 := by
    simp [S, Matrix.sub_mulVec, Matrix.smul_mulVec, he]
  have ht : Sᴴ * S = S * Sᴴ := by
    simp only [S, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_one, smul_sub, smul_smul, mul_comm z (star z), hn]
    abel
  have hp : (S * Sᴴ) *ᵥ v = 0 := by
    rw [← ht, ← Matrix.mulVec_mulVec, hs, Matrix.mulVec_zero]
  have hh := (Matrix.self_mul_conjTranspose_mulVec_eq_zero S v).mp hp
  exact sub_eq_zero.mp (by simpa [S, Matrix.sub_mulVec, Matrix.smul_mulVec] using hh)

theorem pptCanonical_exists_product_ray24 [Nonempty ι] (B : Matrix ι ι ℂ)
    (hp : (Matrix.fromBlocks (Bᴴ * B) B Bᴴ (1 : Matrix ι ι ℂ)).PosSemidef) :
    ∃ (v : ι → ℂ) (z : ℂ), v ≠ 0 ∧
      (∃ x, Matrix.fromBlocks (Bᴴ*B) Bᴴ B (1 : Matrix ι ι ℂ) *ᵥ x =
        Sum.elim (fun i => star z * v i) v) ∧
      (∃ x, Matrix.fromBlocks (Bᴴ*B) B Bᴴ (1 : Matrix ι ι ℂ) *ᵥ x =
        Sum.elim (fun i => z * v i) v) := by
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue B.mulVecLin
  obtain ⟨v,hv,hne⟩ := hz.exists_hasEigenvector
  have he : B *ᵥ v = z • v := Module.End.mem_eigenspace_iff.mp hv
  have ht := normalMatrix_conjugate_eigen24 B (pptCanonical_normal24 B hp) v z he
  obtain ⟨_,_,ha,hb⟩ := pptCanonical_product_ray24 B v hne z he ht
  exact ⟨v,z,hne,ha,hb⟩


open scoped BigOperators in
theorem pptCanonical_product_decomposition_of_basis24 (B : Matrix ι ι ℂ)
    (f : ι → ι → ℂ) (z : ι → ℂ)
    (ht : ∀ j, Bᴴ *ᵥ f j = star (z j) • f j)
    (hres : ∑ j, rankOne (f j) = (1 : Matrix ι ι ℂ)) :
    Matrix.fromBlocks (Bᴴ*B) Bᴴ B (1 : Matrix ι ι ℂ) =
      ∑ j, rankOne (Sum.elim (fun i => star (z j) * f j i) (f j)) := by
  let F := Matrix.fromBlocks Bᴴ 0 1 (0 : Matrix ι ι ℂ)
  let E (P : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
    Matrix.fromBlocks P 0 0 0
  have hf (v : ι → ℂ) : F *ᵥ Sum.elim v 0 = Sum.elim (Bᴴ *ᵥ v) v := by
    funext i
    cases i with
    | inl i => simp [F, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    | inr i => simp [F, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  have hm (v : ι → ℂ) : E (rankOne v) = rankOne (Sum.elim v 0) := by
    ext i j
    cases i <;> cases j <;> simp [E,rankOne]
  have hr (v : (ι ⊕ ι) → ℂ) : F * rankOne v * Fᴴ = rankOne (F *ᵥ v) := by
    change F * Matrix.vecMulVec v (star v) * Fᴴ = Matrix.vecMulVec (F *ᵥ v) (star (F *ᵥ v))
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    congr 1
    rw [Matrix.star_mulVec]
  have hsum : E (∑ j, rankOne (f j)) = ∑ j, E (rankOne (f j)) := by
    ext i j
    cases i <;> cases j <;> simp [E, Matrix.sum_apply]
  calc
    _ = F * E 1 * Fᴴ := by
      have hFc : Fᴴ = Matrix.fromBlocks B 1 0 (0 : Matrix ι ι ℂ) := by
        ext i j
        cases i <;> cases j <;> simp [F, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
      rw [hFc]
      simp [F,E,Matrix.fromBlocks_multiply]
    _ = ∑ j, F * E (rankOne (f j)) * Fᴴ := by
      rw [← hres, hsum, Matrix.mul_sum, Matrix.sum_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hm,hr,hf,ht]
      rfl


open scoped BigOperators in
theorem normalMatrix_spectral_resolution24 (B : Matrix ι ι ℂ)
    (hn : Bᴴ * B = B * Bᴴ) :
    ∃ (f : ι → ι → ℂ) (z : ι → ℂ),
      (∀ j, Bᴴ *ᵥ f j = star (z j) • f j) ∧
      ∑ j, rankOne (f j) = (1 : Matrix ι ι ℂ) := by
  classical
  let A := B+Bᴴ
  let C := Complex.I • (B-Bᴴ)
  have hA : A.IsHermitian := by
    change Aᴴ = A
    simp [A,Matrix.conjTranspose_add,add_comm]
  have hC : C.IsHermitian := by
    change Cᴴ = C
    simp [C,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub, smul_sub]
    abel
  have hAC : A*C=C*A := by
    simp only [A,C,Matrix.mul_smul,Matrix.smul_mul]
    congr 1
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, hn]
    abel
  let L := Matrix.toEuclideanLin A
  let M := Matrix.toEuclideanLin C
  have hL : L.IsSymmetric := Matrix.isHermitian_iff_isSymmetric.mp hA
  have hM : M.IsSymmetric := Matrix.isHermitian_iff_isSymmetric.mp hC
  have hLM : Commute L M := by
    ext x i
    change (A *ᵥ (C *ᵥ (WithLp.ofLp x))) i = (C *ᵥ (A *ᵥ (WithLp.ofLp x))) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAC]
  let V (i : ℂ × ℂ) := Module.End.eigenspace L i.2 ⊓ Module.End.eigenspace M i.1
  let T := (spectrum ℂ M) ×ˢ (spectrum ℂ L)
  have hTm : (spectrum ℂ M).Finite := by
    rw [show spectrum ℂ M = spectrum ℂ C from Matrix.spectrum_toEuclideanLin]
    exact C.finite_spectrum
  have hTl : (spectrum ℂ L).Finite := by
    rw [show spectrum ℂ L = spectrum ℂ A from Matrix.spectrum_toEuclideanLin]
    exact A.finite_spectrum
  letI : Fintype T := (hTm.prod hTl).fintype
  let W : T → Submodule ℂ (EuclideanSpace ℂ ι) := fun i => V i.val
  have ho := (hL.orthogonalFamily_eigenspace_inf_eigenspace hM).comp
    (f := (Subtype.val : T → ℂ × ℂ)) Subtype.val_injective
  have htop : (⨆ i : T, W i) = ⊤ := by
    apply top_unique
    rw [← hL.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute hM hLM]
    refine iSup₂_le fun a b => ?_
    by_cases ha : a ∈ spectrum ℂ L
    · by_cases hb : b ∈ spectrum ℂ M
      · exact le_iSup W ⟨(b,a),⟨hb,ha⟩⟩
      · have hb0 : Module.End.eigenspace M b = ⊥ := by
          by_contra h
          exact hb ((show Module.End.HasEigenvalue M b from h).mem_spectrum)
        simp [hb0]
    · have ha0 : Module.End.eigenspace L a = ⊥ := by
        by_contra h
        exact ha ((show Module.End.HasEigenvalue L a from h).mem_spectrum)
      simp [ha0]
  have hi : DirectSum.IsInternal W := ho.isInternal_iff.mpr
    (by rw [htop, Submodule.top_orthogonal_eq_bot])
  let card := finrank_euclideanSpace (𝕜 := ℂ) (ι := ι)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let β := (hi.subordinateOrthonormalBasis card ho).reindex e.symm
  let γ j : ℂ × ℂ := (hi.subordinateOrthonormalBasisIndex card (e j) ho).val
  let f (j : ι) := WithLp.ofLp (β j)
  let z (j : ι) := (γ j).2 / 2 - Complex.I * (γ j).1 / 2
  have hB (j : ι) : B *ᵥ f j = z j • f j := by
    have hmem : β j ∈ (Module.End.eigenspace L (γ j).2 ⊓ Module.End.eigenspace M (γ j).1) := by
      simpa [β,γ,W,V] using hi.subordinateOrthonormalBasis_subordinate card (e j) ho
    have h1 : A *ᵥ f j = (γ j).2 • f j := congrArg WithLp.ofLp
      (Module.End.mem_eigenspace_iff.mp hmem.1)
    have h2 : C *ᵥ f j = (γ j).1 • f j := congrArg WithLp.ofLp
      (Module.End.mem_eigenspace_iff.mp hmem.2)
    have hmat : B = (1/2 : ℂ) • (A - Complex.I • C) := by
      ext i k
      simp [A,C,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
        mul_sub,← mul_assoc,Complex.I_mul_I]
      ring
    nth_rw 1 [hmat]
    rw [Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,h1,h2]
    ext i
    simp [z,smul_eq_mul]
    ring
  refine ⟨f,z,fun j => normalMatrix_conjugate_eigen24 B hn (f j) (z j) (hB j),?_⟩
  let U := (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix β.toBasis
  have hU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp
    ((EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary β))
  rw [← hU]
  ext i j
  simp [U,f,rankOne,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]

open scoped BigOperators in
theorem pptCanonical_product_decomposition24 (B : Matrix ι ι ℂ)
    (hp : (Matrix.fromBlocks (Bᴴ * B) B Bᴴ (1 : Matrix ι ι ℂ)).PosSemidef) :
    ∃ (f : ι → ι → ℂ) (z : ι → ℂ),
      Matrix.fromBlocks (Bᴴ*B) Bᴴ B (1 : Matrix ι ι ℂ) =
        ∑ j, rankOne (Sum.elim (fun i => star (z j) * f j i) (f j)) := by
  obtain ⟨f,z,ht,hs⟩ := normalMatrix_spectral_resolution24 B (pptCanonical_normal24 B hp)
  exact ⟨f,z,pptCanonical_product_decomposition_of_basis24 B f z ht hs⟩


open scoped BigOperators in
theorem pptGramIdentityCorner_product_decomposition24
    (X Y : Matrix ι ι ℂ) (hY : Yᴴ * Y = 1)
    (hp : (Matrix.fromBlocks (Xᴴ * X) (Yᴴ * X) (Xᴴ * Y)
      (1 : Matrix ι ι ℂ)).PosSemidef) :
    ∃ (f : ι → ι → ℂ) (z : ι → ℂ),
      Matrix.fromBlocks (Xᴴ*X) (Xᴴ*Y) (Yᴴ*X) (1 : Matrix ι ι ℂ) =
        ∑ j, rankOne (Sum.elim (fun i => star (z j) * f j i) (f j)) := by
  let B := Yᴴ * X
  have hY' := Matrix.mul_eq_one_comm.mp hY
  have hb : Bᴴ = Xᴴ*Y := by simp [B,Matrix.conjTranspose_mul]
  have hGram : Bᴴ*B = Xᴴ*X := by
    rw [hb]
    simp only [B, ← Matrix.mul_assoc, Matrix.mul_assoc Xᴴ Y Yᴴ, hY', Matrix.mul_one]
  have h := pptCanonical_product_decomposition24 B (by rw [hGram,hb]; exact hp)
  rw [hGram,hb] at h
  exact h


open scoped BigOperators in
theorem pptGramInvertibleCorner_product_decomposition24
    (X Y : Matrix ι ι ℂ) (hY : IsUnit Y.det)
    (hp : (Matrix.fromBlocks (Xᴴ * X) (Yᴴ * X) (Xᴴ * Y)
      (Yᴴ * Y)).PosSemidef) :
    ∃ (f : ι → ι → ℂ) (z : ι → ℂ),
      Matrix.fromBlocks (Xᴴ*X) (Xᴴ*Y) (Yᴴ*X) (Yᴴ*Y) =
        ∑ j, rankOne (Sum.elim (fun i => star (z j) * f j i) (f j)) := by
  let W := Y⁻¹
  let K (U : Matrix ι ι ℂ) := Matrix.fromBlocks U 0 0 U
  have hc (U : Matrix ι ι ℂ) : (K U)ᴴ = K Uᴴ := by
    ext i j
    cases i <;> cases j <;> simp [K,Matrix.conjTranspose_apply]
  have hblock (U A B C D : Matrix ι ι ℂ) :
      (K U)ᴴ * Matrix.fromBlocks A B C D * K U =
      Matrix.fromBlocks (Uᴴ*A*U) (Uᴴ*B*U) (Uᴴ*C*U) (Uᴴ*D*U) := by
    rw [hc]
    simp [K,Matrix.fromBlocks_multiply]
  have hyw : Y * W = 1 := Matrix.mul_nonsing_inv Y hY
  have hwy : W * Y = 1 := Matrix.nonsing_inv_mul Y hY
  have hg (A B : Matrix ι ι ℂ) : Wᴴ * (Aᴴ * B) * W = (A*W)ᴴ * (B*W) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hnorm : (Matrix.fromBlocks ((X*W)ᴴ*(X*W)) ((Y*W)ᴴ*(X*W))
      ((X*W)ᴴ*(Y*W)) (1 : Matrix ι ι ℂ)).PosSemidef := by
    have g := hp.conjTranspose_mul_mul_same (K W)
    rw [hblock, hg, hg, hg, hg] at g
    simpa only [hyw,Matrix.conjTranspose_one,Matrix.one_mul] using g
  obtain ⟨f,z,hf⟩ := pptGramIdentityCorner_product_decomposition24 (X*W) (Y*W)
    (by simp [hyw]) hnorm
  refine ⟨fun j => Yᴴ *ᵥ f j,z,?_⟩
  have hback (A B : Matrix ι ι ℂ) :
      Yᴴ * ((A*W)ᴴ*(B*W)) * Y = Aᴴ * B := by
    calc
      _ = ((A*W)*Y)ᴴ * ((B*W)*Y) := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by simp [Matrix.mul_assoc,hwy]
  have hk (v : (ι ⊕ ι) → ℂ) : (K Y)ᴴ * rankOne v * K Y = rankOne ((K Y)ᴴ *ᵥ v) := by
    change (K Y)ᴴ * Matrix.vecMulVec v (star v) * K Y =
      Matrix.vecMulVec ((K Y)ᴴ *ᵥ v) (star ((K Y)ᴴ *ᵥ v))
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    congr 1
    rw [Matrix.star_mulVec]
    simp
  calc
    _ = (K Y)ᴴ *
          Matrix.fromBlocks ((X*W)ᴴ*(X*W)) ((X*W)ᴴ*(Y*W)) ((Y*W)ᴴ*(X*W)) 1 * K Y := by
          rw [hblock,hback,hback,hback]
          simp
    _ = _ := by
      rw [hf, Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [hk,hc]
      congr 1
      funext i
      cases i with
      | inl i =>
        simp [K,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Finset.mul_sum,mul_left_comm]
      | inr i => simp [K,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]

open scoped Matrix ComplexOrder BigOperators


open scoped BigOperators in
theorem pptRawRankNInvertibleCorner_product_decomposition24
    (A C D : Matrix ι ι ℂ)
    (hps : (Matrix.fromBlocks A Cᴴ C D).PosSemidef)
    (hp : (Matrix.fromBlocks A C Cᴴ D).PosSemidef)
    (hr : (Matrix.fromBlocks A Cᴴ C D).rank = Fintype.card ι)
    (hd : IsUnit D.det) :
    ∃ (f : ι → ι → ℂ) (z : ι → ℂ),
      Matrix.fromBlocks A Cᴴ C D =
        ∑ j, rankOne (Sum.elim (fun i => star (z j) * f j i) (f j)) := by
  obtain ⟨G,hG⟩ := psd_rectangular_gram24 (Matrix.fromBlocks A Cᴴ C D) hps hr
  let X : Matrix ι ι ℂ := G.submatrix id Sum.inl
  let Y : Matrix ι ι ℂ := G.submatrix id Sum.inr
  have hgram : Matrix.fromBlocks (Xᴴ*X) (Xᴴ*Y) (Yᴴ*X) (Yᴴ*Y) =
      Matrix.fromBlocks A Cᴴ C D := by
    rw [← hG]
    ext i j
    cases i <;> cases j <;> simp [X,Y,Matrix.mul_apply,Matrix.conjTranspose_apply]
  have ha : Xᴴ*X = A := congrArg Matrix.toBlocks₁₁ hgram
  have hb : Xᴴ*Y = Cᴴ := congrArg Matrix.toBlocks₁₂ hgram
  have hc : Yᴴ*X = C := congrArg Matrix.toBlocks₂₁ hgram
  have hdy : Yᴴ*Y = D := congrArg Matrix.toBlocks₂₂ hgram
  have hy : IsUnit Y.det := by
    rw [← hdy, Matrix.det_mul] at hd
    exact isUnit_of_mul_isUnit_right hd
  rw [← hgram]
  exact pptGramInvertibleCorner_product_decomposition24 X Y hy (by rw [ha,hb,hc,hdy]; exact hp)

#print axioms pptRawRankNInvertibleCorner_product_decomposition24
#print axioms pptGramInvertibleCorner_product_decomposition24
#print axioms pptGramIdentityCorner_product_decomposition24
#print axioms pptCanonical_product_decomposition24
#print axioms pptCanonical_product_decomposition_of_basis24
#print axioms pptCanonical_exists_product_ray24
#print axioms pptCanonical_product_ray24
#print axioms pptCanonical_normal24
end ChenDokovic


namespace ChenDokovic
open scoped Matrix ComplexOrder BigOperators
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_rank_principal_le24 {κ : Type*} [Fintype κ] (M : Matrix ι ι ℂ) (f : κ → ι) :
    (M.submatrix f f).rank ≤ M.rank := by
  let E : Matrix ι κ ℂ := (1 : Matrix ι ι ℂ).submatrix id f
  let F : Matrix κ ι ℂ := (1 : Matrix ι ι ℂ).submatrix f id
  have h : F*M*E = M.submatrix f f := by
    dsimp [F,E]
    rw [show id = (Equiv.refl ι : ι ≃ ι) by rfl,
      Matrix.one_submatrix_mul,Matrix.mul_submatrix_one]
    rfl
  rw [← h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem AliceProductCone_finite_sum24 {κ : Type*} [Fintype κ]
    (a b : κ → ℂ) (v : κ → ι → ℂ) :
    AliceProductCone24 (∑ k, rankOne (aliceProductVec24 (a k) (b k) (v k))) := by
  classical
  suffices ∀ s : Finset κ,
      AliceProductCone24 (∑ k ∈ s, rankOne (aliceProductVec24 (a k) (b k) (v k))) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (AliceProductCone24.zero (ι := ι))
  | insert k s hk ih =>
    rw [Finset.sum_insert hk,add_comm, ← one_smul ℝ (rankOne (aliceProductVec24 (a k) (b k) (v k)))]
    exact AliceProductCone24.add_ray _ _ _ _ _ zero_le_one ih

theorem alicePT_involutive24 (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    alicePTBlocks24 (alicePTBlocks24 M) = M := by
  ext i j
  cases i <;> cases j <;> rfl

theorem hermitian_aliceBlockForm24 (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (hM : M.IsHermitian) :
    M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₂₁ᴴ M.toBlocks₂₁ M.toBlocks₂₂ := by
  ext i j
  cases i <;> cases j <;> try rfl
  rename_i i j
  exact (congrArg (fun N : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ => N (Sum.inl i) (Sum.inr j)) hM.eq).symm

theorem ppt_rankN_bottom_cone24 (A C D : Matrix ι ι ℂ)
    (h₁ : (Matrix.fromBlocks A Cᴴ C D).PosSemidef)
    (h₂ : (Matrix.fromBlocks A C Cᴴ D).PosSemidef)
    (hD : IsUnit D.det)
    (hr : (Matrix.fromBlocks A Cᴴ C D).rank = Fintype.card ι ∨
      (Matrix.fromBlocks A C Cᴴ D).rank = Fintype.card ι) :
    AliceProductCone24 (Matrix.fromBlocks A Cᴴ C D) := by
  rcases hr with h|h
  · obtain ⟨f,z,he⟩ := pptRawRankNInvertibleCorner_product_decomposition24 A C D h₁ h₂ h hD
    rw [he]
    simpa [aliceProductVec24] using AliceProductCone_finite_sum24 (fun j => star (z j)) (fun _ => 1) f
  · obtain ⟨f,z,he⟩ := pptRawRankNInvertibleCorner_product_decomposition24 A Cᴴ D (by simpa using h₂) (by simpa using h₁) (by simpa using h) hD
    rw [Matrix.conjTranspose_conjTranspose] at he
    have hc : AliceProductCone24 (Matrix.fromBlocks A C Cᴴ D) := by
      rw [he]
      simpa [aliceProductVec24] using AliceProductCone_finite_sum24 (fun j => star (z j)) (fun _ => 1) f
    exact AliceProductCone_partialTranspose24 _ hc

#print axioms ppt_rankN_bottom_cone24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix ComplexOrder
section

theorem ppt_singular_Fin_succ24 (n : ℕ) (A C D : M24 (Fin (n+1)))
    (h₁ : (Matrix.fromBlocks A Cᴴ C D).PosSemidef)
    (h₂ : (Matrix.fromBlocks A C Cᴴ D).PosSemidef)
    (hd : ¬ IsUnit D.det)
    (lower : ∀ M : M24 (Fin n ⊕ Fin n),
      M.PosSemidef → (alicePTBlocks24 M).PosSemidef → AliceProductCone24 M) :
    AliceProductCone24 (Matrix.fromBlocks A Cᴴ C D) := by
  let e : Fin n ⊕ Unit ≃ Fin (n+1) := Fintype.equivOfCardEq (by simp)
  let A' := A.submatrix e e
  let C' := C.submatrix e e
  let D' := D.submatrix e e
  have h₁' : (Matrix.fromBlocks A' C'ᴴ C' D').PosSemidef := by
    convert h₁.submatrix (Sum.map e e) using 1
    ext i j
    cases i <;> cases j <;> rfl
  have h₂' : (Matrix.fromBlocks A' C' C'ᴴ D').PosSemidef := by
    convert h₂.submatrix (Sum.map e e) using 1
    ext i j
    cases i <;> cases j <;> rfl
  have hd' : ¬ IsUnit D'.det := by
    dsimp [D']
    rwa [Matrix.det_submatrix_equiv_self]
  have h := ppt_singular_det_bottom_from_smaller24 A' C' D' h₁' h₂' hd' lower
  have ht := AliceProductCone_bobReindex24 e.symm _ h
  convert ht using 1
  ext i j
  cases i <;> cases j <;> simp [A',C',D',Matrix.submatrix]

private theorem border_small_corner_step24 {n : ℕ} (hn : n ≤ 3)
    (hnp : 0 < n) (A C D : M24 (Fin n))
    (h₁ : (Matrix.fromBlocks A Cᴴ C D).PosSemidef)
    (h₂ : (Matrix.fromBlocks A C Cᴴ D).PosSemidef)
    (hd : IsUnit D.det) :
    let M := Matrix.fromBlocks A Cᴴ C D
    let P := Matrix.fromBlocks A C Cᴴ D
    AliceProductCone24 M ∨
    ∃ (a b : ℂ) (v : Fin n → ℂ), (a ≠ 0 ∨ b ≠ 0) ∧ v ≠ 0 ∧
      (∃ x, M *ᵥ x = aliceProductVec24 a b v) ∧
      (∃ y, P *ᵥ y = aliceProductVec24 (star a) (star b) v) := by
  let M := Matrix.fromBlocks A Cᴴ C D
  let P := Matrix.fromBlocks A C Cᴴ D
  have hD : D.rank = n := by
    simpa using Matrix.rank_of_isUnit D ((Matrix.isUnit_iff_isUnit_det D).mpr hd)
  have hM : n ≤ M.rank := by
    have hm := matrix_rank_principal_le24 M (Sum.inr : Fin n → Fin n ⊕ Fin n)
    change D.rank ≤ M.rank at hm
    omega
  have hP : n ≤ P.rank := by
    have hm := matrix_rank_principal_le24 P (Sum.inr : Fin n → Fin n ⊕ Fin n)
    change D.rank ≤ P.rank at hm
    omega
  change _ ∨ ∃ a b v, _ ∧ _ ∧ _ ∧ _
  by_cases hbase : M.rank = n ∨ P.rank = n
  · exact Or.inl (ppt_rankN_bottom_cone24 A C D h₁ h₂ hd (by simpa using hbase))
  by_cases hhigh : 3*n < M.rank + P.rank
  · obtain ⟨v,hv,_,_,hx,hy⟩ := ppt_compatible_product_ray_high_rank24 M P
        (by simpa using hhigh) 1 0 (Or.inl one_ne_zero)
    exact Or.inr ⟨1,0,v,Or.inl one_ne_zero,hv,hx,hy⟩
  by_cases hborder : M.rank = n+1 ∧ P.rank = n+1
  · let M' := Matrix.fromBlocks D C Cᴴ A
    let P' := Matrix.fromBlocks D Cᴴ C A
    have heM : M' = M.submatrix (Equiv.sumComm (Fin n) (Fin n)) (Equiv.sumComm (Fin n) (Fin n)) := by
      ext i j
      cases i <;> cases j <;> rfl
    have heP : P' = P.submatrix (Equiv.sumComm (Fin n) (Fin n)) (Equiv.sumComm (Fin n) (Fin n)) := by
      ext i j
      cases i <;> cases j <;> rfl
    have hp₁ : M'.PosSemidef := heM ▸ h₁.submatrix _
    have hp₂ : P'.PosSemidef := heP ▸ h₂.submatrix _
    have r₁ : M'.rank = n+1 := by rw [heM,Matrix.rank_submatrix,hborder.1]
    have r₂ : P'.rank = n+1 := by rw [heP,Matrix.rank_submatrix,hborder.2]
    obtain ⟨t,z,hz,⟨u,hu⟩,⟨v,hv⟩⟩ := ppt44_invertible_first_corner_product_ray24
      (by omega : n < 4) hnp D C A hp₁ hp₂ r₁ r₂ hd
    have transport (H H' : M24 (Fin n ⊕ Fin n)) (w : Fin n ⊕ Fin n → ℂ) (a : ℂ)
        (hH : H' = H.submatrix (Equiv.sumComm (Fin n) (Fin n)) (Equiv.sumComm (Fin n) (Fin n)))
        (hw : H' *ᵥ w = Sum.elim z (a • z)) :
        H *ᵥ (w ∘ Sum.swap) = aliceProductVec24 a 1 z := by
      rw [hH] at hw
      have hww : w = (w ∘ Sum.swap) ∘ (Equiv.sumComm (Fin n) (Fin n)) := by
        funext i
        cases i <;> rfl
      rw [hww] at hw
      rw [Matrix.submatrix_mulVec_equiv] at hw
      funext i
      have hi := congrFun hw (Sum.swap i)
      cases i <;> simpa [aliceProductVec24,Function.comp_def,Pi.smul_apply,smul_eq_mul] using hi
    exact Or.inr ⟨star t,1,z,Or.inr one_ne_zero,hz,
      ⟨u ∘ Sum.swap,transport M M' u (star t) heM hu⟩,
      ⟨v ∘ Sum.swap,by simpa using transport P P' v t heP hv⟩⟩
  have h3 : n=3 := by omega
  subst n
  by_cases h4 : M.rank = 4
  · obtain ⟨a,b,v,hab,hv,hx,hy⟩ := ppt_border45_exists_compatible_ray24 M P h4 (by omega)
    exact Or.inr ⟨a,b,v,hab,hv,hx,hy⟩
  · obtain ⟨a,b,v,hab,hv,hx,hy⟩ := ppt_border45_exists_compatible_ray24 P M (by omega) (by omega)
    exact Or.inr ⟨star a,star b,v,by simpa using hab,hv,hy,by simpa using hx⟩

#print axioms border_small_corner_step24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix ComplexOrder

set_option maxRecDepth 2048 in
theorem ppt_Fin_le_three_separable24 (n : ℕ) (hn : n ≤ 3)
    (M : M24 (Fin n ⊕ Fin n)) (hm : M.PosSemidef)
    (hp : (alicePTBlocks24 M).PosSemidef) : AliceProductCone24 M := by
  induction n with
  | zero =>
    have he : M = 0 := by
      ext i j
      cases i with
      | inl i => exact Fin.elim0 i
      | inr i => exact Fin.elim0 i
    rw [he]
    exact AliceProductCone24.zero
  | succ n ih =>
    apply ppt_separable_of_compatible_ray_or_cone24 _ M hm hp
    intro H hH hP
    have hform := hermitian_aliceBlockForm24 H hH.isHermitian
    generalize hA : H.toBlocks₁₁ = A at hform
    generalize hC : H.toBlocks₂₁ = C at hform
    generalize hD : H.toBlocks₂₂ = D at hform
    rw [hform] at hH hP ⊢
    change (Matrix.fromBlocks A C Cᴴ D).PosSemidef at hP
    by_cases hd : IsUnit D.det
    · exact border_small_corner_step24 hn (by omega) A C D hH hP hd
    · refine Or.inl (ppt_singular_Fin_succ24 n A C D hH hP hd ?_)
      exact ih (by omega)

theorem ppt_two_qubit_separable24 (M : M24 (Fin 2 ⊕ Fin 2))
    (hm : M.PosSemidef) (hp : (alicePTBlocks24 M).PosSemidef) :
    AliceProductCone24 M :=
  ppt_Fin_le_three_separable24 2 (by decide) M hm hp

theorem ppt_qubit_qutrit_separable24 (M : M24 (Fin 3 ⊕ Fin 3))
    (hm : M.PosSemidef) (hp : (alicePTBlocks24 M).PosSemidef) :
    AliceProductCone24 M :=
  ppt_Fin_le_three_separable24 3 (by decide) M hm hp

#print axioms ppt_two_qubit_separable24
#print axioms ppt_qubit_qutrit_separable24
end ChenDokovic
