import GibbsPrimitive
import GibbsBinary
open scoped BigOperators
namespace GibbsFit
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V] [Nonempty V]
variable (s t : E → V) (f : E → ℝ)
inductive Trail : ℕ → V → V → Prop
  | nil (u : V) : Trail 0 u u
  | cons {n : ℕ} (e : E) {v : V} : Trail n (t e) v → Trail (n+1) (s e) v
noncomputable def transfer (i j : V) : ℝ :=
  ∑ e : E, if s e = i ∧ t e = j then Real.exp (-f e) else 0
theorem transfer_nonneg (i j : V) : 0 ≤ transfer s t f i j := by
  apply Finset.sum_nonneg
  intro e _
  split <;> simp [(Real.exp_pos (-f e)).le]
theorem transfer_edge_pos (e : E) : 0 < transfer s t f (s e) (t e) := by
  have h : Real.exp (-f e) ≤ transfer s t f (s e) (t e) := by
    unfold transfer
    have hh := Finset.single_le_sum (f:=fun k => if s k = s e ∧ t k = t e then Real.exp (-f k) else 0)
      (fun k (_ : k ∈ Finset.univ) => by dsimp; split <;> simp [(Real.exp_pos (-f k)).le]) (Finset.mem_univ e)
    simpa using hh
  exact (Real.exp_pos _).trans_le h
theorem matPower_nonneg (A : V → V → ℝ) (hp : ∀ i j, 0 ≤ A i j)
    (n : ℕ) (i j : V) : 0 ≤ matPower A n i j := by
  classical
  induction n generalizing i j with
  | zero => simp [matPower,apply_ite]
  | succ n ih =>
    change 0 ≤ ∑ k, A i k * matPower A n k j
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hp i k) (ih k j))
theorem trail_transfer_positive {n : ℕ} {i j : V} (h : Trail s t n i j) :
    0 < matPower (transfer s t f) n i j := by
  classical
  induction h with
  | nil u => simp [matPower]
  | @cons n e v h ih =>
    change 0 < ∑ k, transfer s t f (s e) k * matPower (transfer s t f) n k v
    exact (mul_pos (transfer_edge_pos s t f e) ih).trans_le
      (Finset.single_le_sum (f:=fun k=>transfer s t f (s e) k * matPower (transfer s t f) n k v)
        (fun j _ => mul_nonneg (transfer_nonneg s t f (s e) j)
          (matPower_nonneg _ (transfer_nonneg s t f) n j v)) (Finset.mem_univ (t e)))
namespace Binary
variable {k : ℕ}
def headTailStart {n : ℕ} (u : Fin (n+k) → Bool) : Fin k → Bool :=
  fun i => u ⟨i.val, by omega⟩
def headTailEnd {n : ℕ} (u : Fin (n+k) → Bool) : Fin k → Bool :=
  fun i => u ⟨n+i.val, by omega⟩

theorem binary_word_trail (n : ℕ) (u : Fin (n+k) → Bool) :
    Trail (@src k) (@dst k) n (headTailStart u) (headTailEnd u) := by
  induction n with
  | zero =>
    have he : headTailStart u = headTailEnd u := by
      funext i
      simp [headTailStart,headTailEnd]
    rw [← he]
    exact .nil _
  | succ n ih =>
    let e : Fin (k+1) → Bool := fun i => u ⟨i.val, by omega⟩
    let tail : Fin (n+k) → Bool := fun i => u ⟨i.val+1, by omega⟩
    have hs : src e = headTailStart u := rfl
    have hm : dst e = headTailStart tail := rfl
    have ht : headTailEnd tail = headTailEnd u := by
      funext i
      apply congrArg u
      exact Fin.ext (by dsimp [tail,headTailEnd]; omega)
    rw [← hs,← ht]
    exact .cons e (hm ▸ ih tail)

theorem binary_connected_in_k (i j : Fin k → Bool) : Trail (@src k) (@dst k) k i j := by
  let u := Fin.append i j
  have hs : headTailStart u = i := by
    funext a
    change u (Fin.castAdd k a) = i a
    simp [u]
  have ht : headTailEnd u = j := by
    funext a
    change Fin.append i j (Fin.natAdd k a) = j a
    exact Fin.append_right _ _ _
  simpa only [hs,ht] using binary_word_trail k u

theorem exact_binary_transfer_eigenpair (f : (Fin (k+1) → Bool) → ℝ) :
    ∃ l : ℝ, 0 < l ∧ ∃ x : (Fin k → Bool) → ℝ, (∀ i, 0 < x i) ∧
      ∀ i, matApply (transfer (@src k) (@dst k) f) x i = l*x i := by
  refine primitive_matrix_has_positive_eigenpair _ (transfer_nonneg _ _ f) ?_ k ?_
  · intro i
    obtain ⟨e,he⟩ := source_surjective k i
    exact ⟨dst e, he ▸ transfer_edge_pos src dst f e⟩
  · intro i j
    exact trail_transfer_positive src dst f (binary_connected_in_k i j)
end Binary
end GibbsFit
