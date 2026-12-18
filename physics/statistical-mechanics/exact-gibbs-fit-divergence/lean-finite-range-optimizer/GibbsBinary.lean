import GibbsPartition
open scoped BigOperators
namespace GibbsFit.Binary
def src {k : ℕ} (e : Fin (k+1) → Bool) : Fin k → Bool := fun i => e i.castSucc
def dst {k : ℕ} (e : Fin (k+1) → Bool) : Fin k → Bool := fun i => e i.succ
theorem source_surjective (k : ℕ) : Function.Surjective (@src k) := by
  intro v
  refine ⟨Fin.snoc v false, ?_⟩
  funext i
  simp [src]

def wordToPath {k n : ℕ} (u : Fin (n+k+1) → Bool) :
    GibbsFit.Path (@src k) (@dst k) (n+1) :=
  ⟨fun i j => u ⟨i.val+j.val, by omega⟩, by
    intro i j h
    funext o
    apply congrArg u
    apply Fin.ext
    dsimp [src, dst]
    omega⟩

def pathToWord {k n : ℕ} (w : GibbsFit.Path (@src k) (@dst k) (n+1)) :
    Fin (n+k+1) → Bool := fun j =>
  w.val ⟨min j.val n, by omega⟩ ⟨j.val - min j.val n, by omega⟩

theorem path_word_inv {k n : ℕ} (u : Fin (n+k+1) → Bool) :
    pathToWord (wordToPath u) = u := by
  funext j
  apply congrArg u
  exact Fin.ext (by dsimp [pathToWord, wordToPath]; omega)

theorem advance_window {k n : ℕ} (w : GibbsFit.Path (@src k) (@dst k) (n+1))
    (i j : ℕ) (hi : i ≤ n) (hj : j ≤ k) (d : ℕ)
    (hd : d ≤ j) (hid : i+d ≤ n) :
    w.val ⟨i, by omega⟩ ⟨j, by omega⟩ =
      w.val ⟨i+d, by omega⟩ ⟨j-d, by omega⟩ := by
  induction d generalizing i j with
  | zero => rfl
  | succ d ih =>
    have hstep := congrFun (w.property ⟨i, by omega⟩ ⟨i+1, by omega⟩ rfl)
      (⟨j-1, by omega⟩ : Fin k)
    dsimp [src, dst] at hstep
    have hj₀ : (⟨j, by omega⟩ : Fin (k+1)) = Fin.succ ⟨j-1, by omega⟩ := Fin.ext (by simp; omega)
    have hh := ih (i+1) (j-1) (by omega) (by omega) (by omega) (by omega)
    rw [hj₀]
    refine hstep.trans (hh.trans ?_)
    exact congrArg₂ w.val (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

theorem word_path_inv {k n : ℕ} (w : GibbsFit.Path (@src k) (@dst k) (n+1)) :
    wordToPath (pathToWord w) = w := by
  apply Subtype.ext
  funext i j
  let d := min (i.val+j.val) n - i.val
  have q := advance_window w i.val j.val (by omega) (by omega) d
    (by dsimp [d]; omega) (by dsimp [d]; omega)
  refine Eq.trans ?_ q.symm
  change w.val _ _ = w.val _ _
  exact congrArg₂ w.val (Fin.ext (by dsimp [d]; omega)) (Fin.ext (by dsimp [d]; omega))

def wordPathEquiv (k n : ℕ) : (Fin (n+k+1) → Bool) ≃
    GibbsFit.Path (@src k) (@dst k) (n+1) where
  toFun := wordToPath
  invFun := pathToWord
  left_inv := path_word_inv
  right_inv := word_path_inv
noncomputable def wordLogPartition {k : ℕ} (f : (Fin (k+1) → Bool) → ℝ) (n : ℕ) : ℝ :=
  Real.log (∑ u : Fin (n+k+1) → Bool,
      Real.exp (-(∑ i : Fin (n+1), f (fun j => u ⟨i.val+j.val, by omega⟩))))

theorem literal_binary_pressure_identification {k : ℕ}
    (f : (Fin (k+1) → Bool) → ℝ) (n : ℕ) :
    wordLogPartition f n = GibbsFit.logPartition (@src k) (@dst k) f (n+1) := by
  unfold wordLogPartition GibbsFit.logPartition
  congr 1
  exact Fintype.sum_equiv (wordPathEquiv k n) _ _ (fun _ => rfl)
end GibbsFit.Binary
