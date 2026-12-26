import RubinsteinDukeOneMarkDominance
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi

open Finset
open scoped BigOperators
namespace RubinsteinDuke

section PositiveResolvent
variable {X : Type*} [Fintype X]

/-- A finite killed generator with nonnegative off-diagonal action at a
zero contact has a strictly positive resolvent of the all-one vector
below any weighted positive-definite threshold. There is no irreducibility
or strict Perron eigenvector assumption. -/
theorem positive_resolvent_of_weighted_coercivity
    (L : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (a : ℝ) (w : X → ℝ)
    (hw : ∀ p, 0 < w p)
    (hPos : ∀ (v : X → ℝ) p, (∀ q, 0 ≤ v q) → v p = 0 → 0 ≤ L v p)
    (hCoer : ∀ v : X → ℝ, v ≠ 0 →
      0 < ∑ p, w p * v p * (-L v p - a * v p)) :
    ∃ x : X → ℝ, (∀ p, 0 < x p) ∧ ∀ p, -L x p - a * x p = 1 := by
  classical
  let H : (X → ℝ) →ₗ[ℝ] (X → ℝ) := -L - a • LinearMap.id
  have hH (v : X → ℝ) (p : X) : H v p = -L v p - a * v p := rfl
  have hInj : Function.Injective H := by
    intro u v huv
    have hz : H (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hn : u - v = 0 := by
      by_contra hne
      have hp := hCoer (u-v) hne
      simp_rw [← hH, hz, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hp
      exact (lt_irrefl _ hp)
    exact sub_eq_zero.mp hn
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective.mp hInj) (fun _ => (1 : ℝ))
  let u : X → ℝ := fun p => max (x p) 0
  let v : X → ℝ := fun p => max (-x p) 0
  have hu (p : X) : 0 ≤ u p := le_max_right _ _
  have hv (p : X) : 0 ≤ v p := le_max_right _ _
  have huv : x = u - v := by
    funext p
    change x p = max (x p) 0 - max (-x p) 0
    by_cases hp : 0 ≤ x p
    · rw [max_eq_left hp, max_eq_right (by linarith : -x p ≤ 0), sub_zero]
    · rw [max_eq_right (le_of_not_ge hp), max_eq_left (by linarith : 0 ≤ -x p)]
      ring
  have hvZero : v = 0 := by
    by_contra hvn
    have hCo := hCoer v hvn
    simp_rw [← hH] at hCo
    have hCross : ∑ p, w p * v p * H u p ≤ 0 := by
      apply Finset.sum_nonpos
      intro p _
      by_cases hp : v p = 0
      · simp [hp]
      · have hxp : x p < 0 := by
          by_contra! hnon
          apply hp
          exact max_eq_right (by linarith)
        have hup : u p = 0 := max_eq_right hxp.le
        have hLu := hPos u p hu hup
        have hHu : H u p ≤ 0 := by rw [hH, hup, mul_zero, sub_zero]; linarith
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw p).le (hv p)) hHu
    have hOne : 0 ≤ ∑ p, w p * v p * H x p := by
      rw [hx]
      apply Finset.sum_nonneg
      intro p _
      exact mul_nonneg (mul_nonneg (hw p).le (hv p)) (by norm_num)
    rw [huv, map_sub] at hOne
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at hOne
    linarith
  have hNonneg (p : X) : 0 ≤ x p := by
    have he := congrFun hvZero p
    change max (-x p) 0 = 0 at he
    have := le_max_left (-x p) 0
    linarith
  refine ⟨x, ?_, ?_⟩
  · intro p
    by_contra! hn
    have hp : x p = 0 := le_antisymm hn (hNonneg p)
    have hLp := hPos x p hNonneg hp
    have hEq : H x p = 1 := congrFun hx p
    rw [hH, hp, mul_zero, sub_zero] at hEq
    linarith
  · intro p
    exact (hH x p).symm.trans (congrFun hx p)

end PositiveResolvent

section MarkedLinear
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def extendValid {k : ℕ} (f : ValidMarks ι k → ℝ) : MarkWeights ι :=
  fun S J => if h : J ⊆ S ∧ J.card = k then f ⟨(S,J),h⟩ else 0

omit [Fintype ι] in
theorem extendValid_on_valid {k : ℕ} (f : ValidMarks ι k → ℝ)
    (S J : Finset ι) (h : J ⊆ S ∧ J.card = k) :
    extendValid f S J = f ⟨(S,J),h⟩ := by simp [extendValid,h]

omit [Fintype ι] in
theorem extendValid_add {k : ℕ} (f g : ValidMarks ι k → ℝ) :
    extendValid (f + g) = fun S J => extendValid f S J + extendValid g S J := by
  funext S J
  by_cases h : J ⊆ S ∧ J.card = k <;> simp [extendValid,h]

omit [Fintype ι] in
theorem extendValid_smul {k : ℕ} (a : ℝ) (f : ValidMarks ι k → ℝ) :
    extendValid (a • f) = fun S J => a * extendValid f S J := by
  funext S J
  by_cases h : J ⊆ S ∧ J.card = k <;> simp [extendValid,h]

omit [Fintype ι] in
theorem markedEdge_add (i j : ι) (f g : MarkWeights ι) (S J : Finset ι) :
    markedEdge i j (fun S J => f S J + g S J) S J =
      markedEdge i j f S J + markedEdge i j g S J := by
  by_cases h : activeEdge i j S
  · simp [markedEdge,h,transportWeights]; ring
  · simp [markedEdge,h]

omit [Fintype ι] in
theorem markedEnd_add (i : ι) (d : ℝ) (f g : MarkWeights ι) (S J : Finset ι) :
    markedEnd d i (fun S J => f S J + g S J) S J =
      markedEnd d i f S J + markedEnd d i g S J := by
  by_cases h : i ∈ S <;> by_cases hj : i ∈ J <;>
    simp [markedEnd,h,hj,killedDeathWeights,birthWeights] <;> ring

end MarkedLinear

theorem markedKilledGenerator_add (n : ℕ) (d : ℝ)
    (f g : MarkWeights (Fin (n + 1))) (S J : Finset (Fin (n + 1))) :
    markedKilledGenerator n d (fun S J => f S J + g S J) S J =
      markedKilledGenerator n d f S J + markedKilledGenerator n d g S J := by
  simp only [markedKilledGenerator, markedEdge_add, markedEnd_add, Finset.sum_add_distrib]
  ring

noncomputable def validMarkedGenerator (n k : ℕ) (d : ℝ) :
    (ValidMarks (Fin (n + 1)) k → ℝ) →ₗ[ℝ] (ValidMarks (Fin (n + 1)) k → ℝ) where
  toFun f p := markedKilledGenerator n d (extendValid f) p.val.1 p.val.2
  map_add' f g := by
    funext p
    change markedKilledGenerator n d (extendValid (f + g)) p.val.1 p.val.2 = _
    rw [extendValid_add, markedKilledGenerator_add]
    rfl
  map_smul' a f := by
    funext p
    change markedKilledGenerator n d (extendValid (a • f)) p.val.1 p.val.2 = _
    rw [extendValid_smul, markedKilledGenerator_scale]
    rfl

theorem validMarkedGenerator_nonnegative_at_zero (n k : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (v : ValidMarks (Fin (n + 1)) k → ℝ) (p : ValidMarks (Fin (n + 1)) k)
    (hv : ∀ q, 0 ≤ v q) (hp : v p = 0) : 0 ≤ validMarkedGenerator n k d v p := by
  have hpos (S J : Finset (Fin (n+1))) (hJ : J ⊆ S) (hc : J.card = p.val.2.card) :
      (fun _ _ => (0 : ℝ)) S J ≤ extendValid v S J := by
    have hh : J ⊆ S ∧ J.card = k := ⟨hJ,hc.trans p.property.2⟩
    rw [extendValid_on_valid v S J hh]
    exact hv _
  have heq : (fun _ _ => (0 : ℝ)) p.val.1 p.val.2 = extendValid v p.val.1 p.val.2 := by
    rw [extendValid_on_valid v _ _ p.property]
    exact hp.symm
  have hL := actual_marked_generator_monotone_at_contact n d hd
    (fun _ _ => 0) (extendValid v) p.val.1 p.val.2 p.property.1 hpos heq
  have h0 : markedKilledGenerator n d (fun _ _ => 0) p.val.1 p.val.2 = 0 := by
    simpa using markedKilledGenerator_scale n d 0 (extendValid v) p.val.1 p.val.2
  rw [h0] at hL
  exact hL

/-- This eliminates the positive one-mark eigenfunction input. The
threshold is a weighted strict quadratic lower bound on the actual
one-mark killed operator, and every nonzero positive-degree sector
eigenvalue is at least that threshold. -/
theorem actual_positive_degree_eigenvalue_ge_one_mark_coercivity
    (n k : ℕ) (hk : 0 < k) (d a b : ℝ) (hd : 0 ≤ d)
    (w : ValidMarks (Fin (n + 1)) 1 → ℝ) (hw : ∀ p, 0 < w p)
    (hCoer : ∀ v : ValidMarks (Fin (n+1)) 1 → ℝ, v ≠ 0 →
      0 < ∑ p, w p * v p * (-validMarkedGenerator n 1 d v p - a * v p))
    (f : MarkWeights (Fin (n+1)))
    (hf : ∀ S J, J ⊆ S → J.card = k →
      markedKilledGenerator n d f S J = -b * f S J)
    (hnz : ∃ S J, J ⊆ S ∧ J.card = k ∧ f S J ≠ 0) :
    a ≤ b := by
  obtain ⟨v,hv,hRes⟩ := positive_resolvent_of_weighted_coercivity
    (validMarkedGenerator n 1 d) a w hw (validMarkedGenerator_nonnegative_at_zero n 1 d hd) hCoer
  let g := extendValid v
  have hg (S : Finset (Fin (n+1))) (r : Fin (n+1)) (hr : r ∈ S) : 0 < g S {r} := by
    have hh : ({r} : Finset (Fin (n+1))) ⊆ S ∧ ({r} : Finset (Fin (n+1))).card = 1 :=
      ⟨Finset.singleton_subset_iff.mpr hr,Finset.card_singleton r⟩
    change 0 < extendValid v S {r}
    rw [extendValid_on_valid v _ _ hh]
    exact hv _
  have hSuper (S : Finset (Fin (n+1))) (r : Fin (n+1)) (hr : r ∈ S) :
      markedKilledGenerator n d g S {r} ≤ -a * g S {r} := by
    let p : ValidMarks (Fin (n+1)) 1 :=
      ⟨(S,{r}),Finset.singleton_subset_iff.mpr hr,Finset.card_singleton r⟩
    have hE := hRes p
    change -markedKilledGenerator n d g S {r} - a * v p = 1 at hE
    have hg' : g S {r} = v p := extendValid_on_valid v _ _ p.property
    rw [← hg'] at hE
    linarith
  exact actual_one_mark_supersolution_dominates_every_marked_eigenvalue n k hk d a b hd
    g f hg hSuper hf hnz

end RubinsteinDuke

#print axioms RubinsteinDuke.positive_resolvent_of_weighted_coercivity
#print axioms RubinsteinDuke.validMarkedGenerator_nonnegative_at_zero
#print axioms RubinsteinDuke.actual_positive_degree_eigenvalue_ge_one_mark_coercivity
