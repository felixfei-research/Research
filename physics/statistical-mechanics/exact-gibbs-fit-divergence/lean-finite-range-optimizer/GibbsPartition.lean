import GibbsWalk
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open scoped BigOperators
open Filter Set
namespace GibbsFit
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (s t : E → V)
def Path (n : ℕ) := {w : Fin n → E //
  ∀ i j, i.val + 1 = j.val → t (w i) = s (w j)}
noncomputable instance (n : ℕ) : Fintype (Path s t n) := by
  unfold Path
  exact Fintype.ofFinite _

def Walk.sequence : {n : ℕ} → {v : V} → Walk s t n v → Fin n → E
  | _, _, .nil _ => Fin.elim0
  | _, _, .cons e w => Fin.cons e (Walk.sequence w)

theorem Walk.sequence_root {n : ℕ} {v : V} (w : Walk s t (n+1) v) :
    s (w.sequence s t 0) = v := by cases w; simp [Walk.sequence]

theorem Walk.sequence_path {n : ℕ} {v : V} (w : Walk s t n v) :
    ∀ i j, i.val+1=j.val → t (w.sequence s t i) = s (w.sequence s t j) := by
  induction w with
  | nil => intro i; exact Fin.elim0 i
  | @cons n e w ih =>
    intro i j h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp at h
      | succ j =>
        have hj : j.val = 0 := by simp at h; omega
        cases n with
        | zero => exact Fin.elim0 j
        | succ n =>
          have : j = 0 := Fin.ext hj
          subst j
          simpa [Walk.sequence] using (w.sequence_root s t).symm
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at h
      | succ j =>
        simp only [Walk.sequence, Fin.cons_succ]
        exact ih i j (by simp at h; omega)

variable (f : E → ℝ)
theorem Walk.energy_sequence {n : ℕ} {v : V} (w : Walk s t n v) :
    w.energy s t f = ∑ i, f (w.sequence s t i) := by
  induction w with
  | nil => simp [Walk.energy]
  | cons e w ih =>
    rw [Fin.sum_univ_succ]
    simp [Walk.energy, Walk.sequence, ih]

def Path.front {m n : ℕ} (w : Path s t (m+n)) : Path s t m :=
  ⟨fun i => w.val (Fin.castAdd n i), fun i j h => w.property _ _ h⟩
def Path.back {m n : ℕ} (w : Path s t (m+n)) : Path s t n :=
  ⟨fun i => w.val (Fin.natAdd m i), fun i j h => w.property _ _ (by simp; omega)⟩
theorem Path.split_injective (m n : ℕ) :
    Function.Injective (fun w : Path s t (m+n) => (w.front s t, w.back s t)) := by
  intro a b h
  apply Subtype.ext
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact congrFun (congrArg Subtype.val (congrArg Prod.fst h)) j
  · exact congrFun (congrArg Subtype.val (congrArg Prod.snd h)) j

noncomputable def logPartition (n : ℕ) : ℝ :=
  Real.log (∑ w : Path s t n, Real.exp (-(∑ i, f (w.val i))))

theorem path_logPartition_lower
    (hs : Function.Surjective s) (q : E → ℝ) (hq : Flow s t q) (n : ℕ) :
    - (n:ℝ) * mean q f ≤ logPartition s t f n := by
  classical
  obtain ⟨v,w,hw⟩ := exists_literal_walk_of_at_most_mean_energy s t f hs q hq n
  let x : Path s t n := ⟨w.sequence s t,w.sequence_path s t⟩
  have hf : Real.exp (-(∑ i, f (x.val i))) ≤
      ∑ x : Path s t n, Real.exp (-(∑ i, f (x.val i))) :=
    Finset.single_le_sum (f := fun y : Path s t n => Real.exp (-(∑ i, f (y.val i)))) (fun y _ => (Real.exp_pos _).le) (Finset.mem_univ x)
  have h₁ := Real.log_le_log (Real.exp_pos _) hf
  rw [Real.log_exp] at h₁
  have h₂ := Walk.energy_sequence s t f w
  change - (n:ℝ) * mean q f ≤ _
  change _ ≤ logPartition s t f n at h₁
  change w.energy s t f = ∑ i, f (x.val i) at h₂
  rw [← h₂] at h₁
  linarith
theorem path_sum_pos (hs : Function.Surjective s) (q : E → ℝ) (hq : Flow s t q)
    (n : ℕ) : 0 < ∑ w : Path s t n, Real.exp (-(∑ i, f (w.val i))) := by
  classical
  obtain ⟨v,w,-⟩ := exists_literal_walk_of_at_most_mean_energy s t f hs q hq n
  let x : Path s t n := ⟨w.sequence s t,w.sequence_path s t⟩
  exact (Real.exp_pos (-(∑ i, f (x.val i)))).trans_le
    (Finset.single_le_sum (f := fun y : Path s t n => Real.exp (-(∑ i, f (y.val i))))
      (fun y _ => (Real.exp_pos _).le) (Finset.mem_univ x))

theorem logPartition_subadditive (hs : Function.Surjective s) (q : E → ℝ) (hq : Flow s t q) :
    Subadditive (logPartition s t f) := by
  intro m n
  classical
  let φ : Path s t (m+n) → Path s t m × Path s t n :=
    fun w => (w.front s t,w.back s t)
  let W : Path s t m × Path s t n → ℝ := fun p =>
    Real.exp (-(∑ i, f (p.1.val i))) * Real.exp (-(∑ i, f (p.2.val i)))
  have hi : Function.Injective φ := Path.split_injective s t m n
  have he (w : Path s t (m+n)) : W (φ w) = Real.exp (-(∑ i, f (w.val i))) := by
    dsimp only [W, φ, Path.front, Path.back]
    rw [← Real.exp_add, Fin.sum_univ_add, neg_add]
  have hsum :
      (∑ w : Path s t (m+n), Real.exp (-(∑ i, f (w.val i)))) ≤
      (∑ w : Path s t m, Real.exp (-(∑ i, f (w.val i)))) *
      (∑ w : Path s t n, Real.exp (-(∑ i, f (w.val i)))) := by
    simp_rw [← he]
    rw [← Finset.sum_image (f := W) (fun a _ b _ h => hi h), Finset.sum_mul_sum]
    change _ ≤ ∑ i, ∑ j, W (i,j)
    rw [← Fintype.sum_prod_type W]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro p _ _
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  unfold logPartition
  rw [← Real.log_mul (path_sum_pos s t f hs q hq m).ne'
    (path_sum_pos s t f hs q hq n).ne']
  exact Real.log_le_log (path_sum_pos s t f hs q hq (m+n)) hsum

theorem exists_path_pressure (hs : Function.Surjective s) (q : E → ℝ) (hq : Flow s t q) :
    ∃ L : ℝ, Tendsto (fun n => logPartition s t f n / n) atTop (nhds L) ∧
      ∀ p, Flow s t p → -mean p f ≤ L := by
  let had := logPartition_subadditive s t f hs q hq
  have hl (r : E → ℝ) (hr : Flow s t r) {n : ℕ} (hn : n ≠ 0) :
      -mean r f ≤ logPartition s t f n / n := by
    apply (le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)).2
    nlinarith [path_logPartition_lower s t f hs r hr n]
  have hb : BddBelow (Set.range fun n => logPartition s t f n / n) := by
    refine ⟨min 0 (-mean q f), ?_⟩
    rintro _ ⟨n,rfl⟩
    by_cases hn : n = 0
    · subst n
      simp
    · exact (min_le_right _ _).trans (hl q hq hn)
  have ht := had.tendsto_lim hb
  refine ⟨had.lim, ht, fun p hp => ?_⟩
  apply ge_of_tendsto ht
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact hl p hp hn
end GibbsFit
