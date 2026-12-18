import MZTheoremSix
import MZSampleProbability
import MZMaximalCoupling

open scoped BigOperators
open MZCompletion
namespace MZSample

abbrev ObservedCoordinate (n d : ℕ) :=
  (Fin (n+1) × Fin (d+1)) ⊕ (Fin n × Fin (d+1) × Fin (d+1))

noncomputable def indicator {A : Type*} [DecidableEq A] (a b : A) : ℝ :=
  if a=b then 1 else 0

noncomputable def lowPos {n : ℕ} (k : Fin n) (i : Fin (n-k.val)) : Fin (n+1) :=
  ⟨i.val,by have := i.isLt; omega⟩
noncomputable def highPos {n : ℕ} (k : Fin n) (i : Fin (n-k.val)) : Fin (n+1) :=
  ⟨i.val+k.val+1,by have := i.isLt; omega⟩

noncomputable def observeWord {n d : ℕ} (z : ObservedCoordinate n d) (w : Word n d) : ℝ :=
  match z with
  | .inl (i,a) => indicator (w i) a
  | .inr (k,a,b) =>
    (∑ i : Fin (n-k.val),indicator (w (lowPos k i)) a*indicator (w (highPos k i)) b) /
      (n-k.val : ℕ)

theorem observeWord_nonneg {n d : ℕ} (z : ObservedCoordinate n d) (w : Word n d) :
    0≤observeWord z w := by
  rcases z with ⟨i,a⟩ | ⟨k,a,b⟩
  · simp only [observeWord,indicator]; split <;> norm_num
  · apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun i _ => by unfold indicator; split <;> split <;> norm_num

theorem observeWord_le_one {n d : ℕ} (z : ObservedCoordinate n d) (w : Word n d) :
    observeWord z w ≤ 1 := by
  rcases z with ⟨i,a⟩ | ⟨k,a,b⟩
  · simp only [observeWord,indicator]; split <;> norm_num
  · have hpos : (0:ℝ) < ((n-k.val:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt k.isLt
    change _ / ((n-k.val:ℕ):ℝ) ≤ _
    apply (div_le_iff₀ hpos).mpr
    rw [one_mul]
    calc
      _ ≤ ∑ _ : Fin (n-k.val), (1:ℝ) :=
        Finset.sum_le_sum fun i _ => by unfold indicator; split <;> split <;> norm_num
      _ = _ := by simp

noncomputable def marginal {n d B : ℕ} (samples : Fin B → Word n d) (i : Fin (n+1)) (a : Fin (d+1)) : ℝ :=
  empirical B (observeWord (.inl (i,a))) samples

noncomputable def corrected {n d B : ℕ} (π : Fin (d+1) → ℝ)
    (samples : Fin B → Word n d) (w : Fin B) (i : Fin (n+1)) (a : Fin (d+1)) : ℝ :=
  correction (marginal samples i) π (samples w i) a

theorem marginal_nonneg {n d B : ℕ} (samples : Fin B → Word n d) (i : Fin (n+1)) (a : Fin (d+1)) :
    0 ≤ marginal samples i a := by
  exact div_nonneg (Finset.sum_nonneg fun _ _ => observeWord_nonneg _ _) (by positivity)

theorem marginal_one {n d B : ℕ} (hB : 0<B) (samples : Fin B → Word n d) (i : Fin (n+1)) :
    (∑ a,marginal samples i a)=1 := by
  unfold marginal empirical
  rw [←Finset.sum_div,Finset.sum_comm]
  have hh (b : Fin B) : (∑ a, observeWord (.inl (i,a)) (samples b))=1 := by
    simp [observeWord,indicator]
  simp [hh,show (B:ℝ)≠0 by exact_mod_cast hB.ne']

theorem sample_mean_via_marginal {n d B : ℕ} (samples : Fin B → Word n d)
    (i : Fin (n+1)) (f : Fin (d+1) → ℝ) :
    (∑ w,f (samples w i))/B = ∑ a,marginal samples i a*f a := by
  simp only [marginal,empirical,div_mul_eq_mul_div,←Finset.sum_div,Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp [observeWord,indicator,ite_mul]

theorem corrected_obs_marginal {n d B : ℕ} (hB : 0<B) (π : Fin (d+1) → ℝ)
    (hπ : ∑ a,π a=1) (hπ0 : ∀ a,0≤π a)
    (samples : Fin B → Word n d) (i : Fin (n+1)) (a : Fin (d+1)) :
    (∑ w,corrected π samples w i a)/B = π a := by
  change (∑ w, (fun b => correction (marginal samples i) π b a) (samples w i))/B = _
  rw [sample_mean_via_marginal samples i (fun b => correction (marginal samples i) π b a)]
  exact correction_marginal _ _ (marginal_one hB samples i) hπ (marginal_nonneg samples i) hπ0 a

theorem corrected_row {n d B : ℕ} (hB : 0<B) (π : Fin (d+1) → ℝ)
    (hπ : ∑ a,π a=1) (samples : Fin B → Word n d) (w : Fin B) (i : Fin (n+1)) :
    ∑ a,corrected π samples w i a = 1 :=
  correction_rows _ _ (marginal_one hB samples i) hπ _

theorem corrected_nonnegative {n d B : ℕ} (hB : 0<B) (π : Fin (d+1) → ℝ)
    (hπ0 : ∀ a,0≤π a) (samples : Fin B → Word n d) (w : Fin B) (i : Fin (n+1)) (a : Fin (d+1)) :
    0≤corrected π samples w i a :=
  correction_nonneg _ _ (marginal_one hB samples i) (marginal_nonneg samples i) hπ0 _ _

theorem corrected_average_mismatch {n d B : ℕ} (hB : 0<B) (π : Fin (d+1) → ℝ)
    (hπ : ∑ a,π a=1) (hπ0 : ∀ a,0≤π a) (samples : Fin B → Word n d) (i : Fin (n+1)) :
    (∑ w,(1-corrected π samples w i (samples w i)))/B =
      (∑ a, |marginal samples i a-π a|)/2 := by
  change (∑ w,(fun a => 1-correction (marginal samples i) π a a) (samples w i))/B = _
  rw [sample_mean_via_marginal samples i (fun a => 1-correction (marginal samples i) π a a)]
  exact correction_mismatch _ _ (marginal_one hB samples i) hπ (marginal_nonneg samples i) hπ0

end MZSample
