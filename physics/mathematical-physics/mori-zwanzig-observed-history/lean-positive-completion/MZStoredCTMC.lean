import MZStoredLabel

open scoped BigOperators Matrix Matrix.Norms.Operator
open MZCompletion
namespace MZSample

theorem transition_row_generic {I : Type} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) (h t : ℝ) (hr : ∀ x,∑ y,S x y=1) (x : I) :
    ∑ y,transition S h t x y=1 := by
  have he : ∀ k x, ∑ y,(S^k) x y=1 := by
    intro k; induction k with
    | zero => intro x; simp [Matrix.one_apply]
    | succ k ih =>
      intro x
      rw [pow_succ']
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [←Finset.mul_sum,ih,mul_one]
      exact hr x
  let u : I → ℝ := fun y => if y=x then 1 else 0
  let v : I → ℝ := fun _ => 1
  have hpair (A : Matrix I I ℝ) : MZCompletion.matrixPair u v A = ∑ y,A x y := by
    simp [MZCompletion.matrixPair,u,v,ite_mul]
  have hh := matrixPair_poisson S h t u v
  simp only [hpair,he,mul_one] at hh
  exact hh.unique (poisson_mass _)

theorem transition_stationary_generic {I : Type} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) (h t : ℝ) (ρ F : I → ℝ)
    (hs : ∀ f : I → ℝ, (∑ i,ρ i*(S *ᵥ f) i) = ∑ i,ρ i*f i) :
    (∑ i,ρ i*(transition S h t *ᵥ F) i) = ∑ i,ρ i*F i := by
  have hpow (k : ℕ) (f : I → ℝ) : (∑ i,ρ i*((S^k) *ᵥ f) i) = ∑ i,ρ i*f i := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',←Matrix.mulVec_mulVec,hs,ih]
  have hpair (A : Matrix I I ℝ) : matrixPair ρ F A = ∑ i,ρ i*(A *ᵥ F) i := by
    simp only [matrixPair,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]
  have hh := matrixPair_poisson S h t ρ F
  simp only [hpair,hpow] at hh
  have hmass := (poisson_mass (t/h)).mul_right (∑ i,ρ i*F i)
  simp only [one_mul] at hmass
  exact hh.unique hmass

theorem transition_positive_generic {I : Type} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) {h t : ℝ} (hh : 0<h) (ht : 0<t) (a b : I)
    (hn : ∀ k,0≤(S^k) a b) (hp : ∃ k,0<(S^k) a b) :
    0 < transition S h t a b := by
  have he := transition_entry_hasSum S h t a b
  obtain ⟨k,hk⟩ := hp
  rw [←he.tsum_eq]
  exact he.summable.tsum_pos
    (fun j => mul_nonneg (by unfold poissonWeight; positivity) (hn j)) k
    (mul_pos (by unfold poissonWeight; positivity) hk)

theorem storedTick_row {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    {Q : I → A → ℝ} (hq : ∀ i a,0≤Q i a) (hrow : ∀ i,∑ a,Q i a=1)
    (S : Matrix I I ℝ) (hr : ∀ i,∑ j,S i j=1) (x : Active Q) :
    ∑ y,storedTick Q S x y=1 := by
  have he : emit Q *ᵥ (fun _ => 1) = fun _ => 1 := by
    rw [emit_label hq (fun (_ : A) => 1)]
    funext i
    simp [emissionMean,hrow]
  have hx : (storedTick Q S *ᵥ (fun _ => 1)) x = 1 := by
    rw [storedTick,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,he,lift_base_action]
    simpa [Matrix.mulVec,dotProduct] using hr x.val.1
  simpa [Matrix.mulVec,dotProduct] using hx

theorem storedTick_pow_pos {W A : Type} [Fintype W] [Fintype A] [DecidableEq W] [DecidableEq A]
    {N : ℕ} {Q : Hidden W N → A → ℝ} (hq : ∀ i a,0≤Q i a)
    (hrow : ∀ i,∑ a,Q i a=1) (p : W → ℝ) (hp : ∀ w,0<p w) (hs : ∑ w,p w=1)
    (x y : Active Q) :
    ∃ k,0<((storedTick Q (tick N p))^k) x y := by
  obtain ⟨u,hu⟩ : ∃ u, 0<tick N p x.val.1 u := by
    by_contra! H
    have he := Finset.sum_nonpos (fun u (_ : u ∈ Finset.univ) => H u)
    rw [tick_row_one N hs x.val.1] at he
    norm_num at he
  obtain ⟨k,hk⟩ := tick_irreducible N hp u y.val.1
  have h1 : 0<(tick N p ^ 1) x.val.1 u := by simpa using hu
  have hh := positive_pow_trans N (fun w => (hp w).le) h1 hk
  rw [Nat.add_comm] at hh
  refine ⟨k+1,?_⟩
  rw [storedPow_entry hq hrow]
  exact mul_pos hh y.property

theorem storedTick_pow_nonneg {W A : Type} [Fintype W] [Fintype A] [DecidableEq W] [DecidableEq A]
    {N : ℕ} {Q : Hidden W N → A → ℝ} (hq : ∀ i a,0≤Q i a)
    (hrow : ∀ i,∑ a,Q i a=1) (p : W → ℝ) (hp : ∀ w,0≤p w) (k : ℕ)
    (x y : Active Q) :
    0≤((storedTick Q (tick N p))^k) x y := by
  cases k with
  | zero => by_cases H : x=y <;> simp [H]
  | succ k =>
    rw [storedPow_entry hq hrow]
    exact mul_nonneg (tick_pow_nonneg N hp _ _ _) y.property.le

end MZSample
