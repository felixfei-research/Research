import MZTheoremSix
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators Matrix Matrix.Norms.Operator
open MZCompletion
namespace MZSample

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

abbrev Active (Q : I → A → ℝ) := {x : I × A // 0 < Q x.1 x.2}

noncomputable def liftBase (Q : I → A → ℝ) : Matrix (Active Q) I ℝ := by
  classical
  exact fun x i => if x.val.1=i then 1 else 0

noncomputable def emit (Q : I → A → ℝ) : Matrix I (Active Q) ℝ := by
  classical
  exact fun i x => if x.val.1=i then Q i x.val.2 else 0

noncomputable def storedTick (Q : I → A → ℝ) (S : Matrix I I ℝ) :
    Matrix (Active Q) (Active Q) ℝ := liftBase Q * S * emit Q

theorem lift_base_action (Q : I → A → ℝ) (f : I → ℝ) (x : Active Q) :
    (liftBase Q *ᵥ f) x = f x.val.1 := by
  classical
  simp [liftBase,Matrix.mulVec,dotProduct,ite_mul,eq_comm]

theorem emit_apply {Q : I → A → ℝ} (hq : ∀ i a,0≤Q i a)
    (f : Active Q → ℝ) (i : I) :
    (emit Q *ᵥ f) i =
      ∑ a, (if h : 0<Q i a then Q i a*f ⟨(i,a),h⟩ else 0) := by
  classical
  let g (x : I × A) := if h : 0<Q x.1 x.2 then
    (if x.1=i then Q i x.2*f ⟨x,h⟩ else 0) else 0
  have hzero (x : I × A) (hx : ¬0<Q x.1 x.2) : g x=0 := by simp [g,hx]
  have hsum : (∑ x : Active Q, emit Q i x * f x) = ∑ x : I × A,g x := by
    calc
      _ = ∑ x : Active Q,g x.val := by
        apply Finset.sum_congr rfl
        intro x _
        simp [emit,g,x.property,ite_mul]
      _ = ∑ x ∈ Finset.univ.filter (fun x : I × A => 0<Q x.1 x.2), g x := by
        rw [← Finset.subtype_univ (fun x : I × A => 0<Q x.1 x.2), Finset.sum_subtype_eq_sum_filter]
      _ = _ := Finset.sum_filter_of_ne (fun x _ hx => by
        by_contra hc
        exact hx (hzero x hc))
  rw [Matrix.mulVec,dotProduct,hsum,Fintype.sum_prod_type]
  have hg (j : I) : (∑ a,g (j,a)) =
      if j=i then ∑ a,(if h : 0<Q i a then Q i a*f ⟨(i,a),h⟩ else 0) else 0 := by
    by_cases h : j=i
    · subst j; simp [g]
    · simp [g,h]
  simp [hg]

theorem emit_lift {Q : I → A → ℝ} (hq : ∀ i a,0≤Q i a) (hrow : ∀ i,∑ a,Q i a=1) :
    emit Q * liftBase Q = 1 := by
  classical
  ext i j
  have hh := emit_apply hq (fun x => liftBase Q x j) i
  change (emit Q * liftBase Q) i j = _ at hh
  rw [hh]
  by_cases h : i=j
  · subst j
    have H (a : A) : (if h : 0<Q i a then Q i a*liftBase Q ⟨(i,a),h⟩ i else 0) = Q i a := by
      by_cases hh : 0<Q i a
      · simp [hh,liftBase]
      · simp [hh,le_antisymm (le_of_not_gt hh) (hq i a)]
    simp [H,hrow]
  · simp [liftBase,h]

theorem storedTick_entry (Q : I → A → ℝ) (S : Matrix I I ℝ) (x y : Active Q) :
    storedTick Q S x y=S x.val.1 y.val.1*Q y.val.1 y.val.2 := by
  classical
  have h (j : I) : (liftBase Q * S) x j = S x.val.1 j := by
    simp [liftBase,Matrix.mul_apply,ite_mul,eq_comm]
  simp [storedTick,Matrix.mul_apply,emit,h,mul_ite,eq_comm]

theorem storedTick_pow {Q : I → A → ℝ} (hq : ∀ i a,0≤Q i a) (hrow : ∀ i,∑ a,Q i a=1)
    (S : Matrix I I ℝ) (k : ℕ) :
    (storedTick Q S)^(k+1) = liftBase Q * S^(k+1) * emit Q := by
  induction k with
  | zero => simp [storedTick]
  | succ k ih =>
    rw [pow_succ (storedTick Q S) (k+1),ih,pow_succ S (k+1)]
    unfold storedTick
    simp only [Matrix.mul_assoc]
    have h (X : Matrix I (Active Q) ℝ) : emit Q * (liftBase Q * X) = X := by
      rw [←Matrix.mul_assoc,emit_lift hq hrow,Matrix.one_mul]
    rw [h]

theorem storedPow_entry {Q : I → A → ℝ} (hq : ∀ i a,0≤Q i a) (hrow : ∀ i,∑ a,Q i a=1)
    (S : Matrix I I ℝ) (k : ℕ) (x y : Active Q) :
    ((storedTick Q S)^(k+1)) x y=(S^(k+1)) x.val.1 y.val.1*Q y.val.1 y.val.2 := by
  rw [storedTick_pow hq hrow]
  exact storedTick_entry Q _ x y

noncomputable def emissionMean (Q : I → A → ℝ) (f : A → ℝ) (i : I) : ℝ :=
  ∑ a,Q i a*f a

noncomputable def storedMass (Q : I → A → ℝ) (ρ : I → ℝ) (x : Active Q) : ℝ :=
  ρ x.val.1 * Q x.val.1 x.val.2

theorem stored_weighted_sum (Q : I → A → ℝ) (ρ : I → ℝ) (f : Active Q → ℝ) :
    (∑ x,storedMass Q ρ x*f x) = ∑ i,ρ i*(emit Q *ᵥ f) i := by
  classical
  simp only [storedMass,Matrix.mulVec,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [emit,ite_mul,zero_mul,mul_ite]
  simp only [mul_zero]
  rw [Finset.sum_ite_eq]
  simp [mul_assoc]

theorem emit_test_product {Q : I → A → ℝ} (hq : ∀ i a,0≤Q i a)
    (f : A → ℝ) (g : I → ℝ) (i : I) :
    (emit Q *ᵥ (fun x => f x.val.2 * g x.val.1)) i =
      emissionMean Q f i * g i := by
  rw [emit_apply hq,emissionMean,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : 0<Q i a
  · simp [ha,mul_assoc]
  · simp [ha,le_antisymm (le_of_not_gt ha) (hq i a)]

theorem emit_label {Q : I → A → ℝ} (hq : ∀ i a,0≤Q i a) (f : A → ℝ) :
    emit Q *ᵥ (fun x => f x.val.2) = emissionMean Q f := by
  funext i
  simpa only [mul_one] using emit_test_product hq f (fun _ => 1) i

theorem storedTick_mass {Q : I → A → ℝ} (hq : ∀ i a,0≤Q i a)
    (hrow : ∀ i,∑ a,Q i a=1) (S : Matrix I I ℝ) (ρ : I → ℝ)
    (hstat : ∀ f : I → ℝ, (∑ i,ρ i*(S *ᵥ f) i) = ∑ i,ρ i*f i)
    (f : Active Q → ℝ) :
    (∑ x,storedMass Q ρ x*(storedTick Q S *ᵥ f) x) = ∑ x,storedMass Q ρ x*f x := by
  rw [stored_weighted_sum,stored_weighted_sum,storedTick]
  simp only [←Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_mulVec,emit_lift hq hrow,Matrix.one_mulVec]
  exact hstat _

theorem storedLag_positive_tick {Q : I → A → ℝ} (hq : ∀ i a,0≤Q i a) (hrow : ∀ i,∑ a,Q i a=1)
    (S : Matrix I I ℝ) (ρ : I → ℝ) (k : ℕ) (f g : A → ℝ) :
    (∑ x,storedMass Q ρ x * (f x.val.2 *
      ((storedTick Q S)^(k+1) *ᵥ (fun y => g y.val.2)) x)) =
      ∑ i,ρ i*(emissionMean Q f i * ((S^(k+1)) *ᵥ emissionMean Q g) i) := by
  rw [storedTick_pow hq hrow,stored_weighted_sum]
  simp only [← Matrix.mulVec_mulVec,emit_label hq,lift_base_action,emit_test_product hq]

end MZSample
