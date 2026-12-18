import NashGraph
import NishimoriMerge

noncomputable section
namespace NishimoriOrder
open MeasureTheory Finset Set
open scoped BigOperators

def orderedVote {b : ℕ} (v : LocalEdge b → Bool) (i j : Fin b) : Bool :=
  if h : i < j then !v ⟨(i,j),h⟩
  else if h' : j < i then !v ⟨(j,i),h'⟩ else false

def pairScore {b : ℕ} (v : LocalEdge b → Bool) (a : Spin (Fin b)) : ℤ :=
  NishimoriMerge.score (orderedVote v) a

def bestOrientation {b : ℕ} (v : LocalEdge b → Bool) : Spin (Fin b) :=
  Classical.choose (Finset.exists_max_image univ (pairScore v)
    (univ_nonempty : (univ : Finset (Spin (Fin b))).Nonempty))

theorem bestOrientation_spec {b : ℕ} (v : LocalEdge b → Bool) (a : Spin (Fin b)) :
    pairScore v a ≤ pairScore v (bestOrientation v) :=
  (Classical.choose_spec (Finset.exists_max_image univ (pairScore v)
    (univ_nonempty : (univ : Finset (Spin (Fin b))).Nonempty))).2 a (mem_univ _)

theorem bestOrientation_agrees {b : ℕ} (v : LocalEdge b → Bool)
    (good truth : Spin (Fin b))
    (hg : ∀ e : LocalEdge b, good e.val.1 = true → good e.val.2 = true →
      (!(v e)) = (truth e.val.1 ^^ truth e.val.2))
    (hbig : 2*NishimoriMerge.size (fun i => !good i) < NishimoriMerge.size good) :
    ∃ s : Bool, ∀ i, good i = true → bestOrientation v i = (truth i ^^ s) := by
  apply NishimoriMerge.all_maximizers good truth _ (orderedVote v) _ hbig
    (bestOrientation_spec v)
  intro i j hn hi hj
  rcases lt_or_gt_of_ne hn with h|h
  · unfold orderedVote
    rw [dif_pos h]
    exact hg ⟨(i,j),h⟩ hi hj
  · unfold orderedVote
    rw [dif_neg (not_lt_of_gt h),dif_pos h,Bool.xor_comm]
    exact hg ⟨(j,i),h⟩ hj hi

def estimateChildren {b l : ℕ} (α : ℝ) (r : LocalEdge b → Fin l × Fin l → ℝ)
    (est : (LocalEdge l → ℝ) → Spin (Fin l))
    (y : SplitEdge b l → ℝ) : Spin (Fin b × Fin l) :=
  let child (i : Fin b) := est (fun e => y (Sum.inl (i,e)))
  let v (e : LocalEdge b) := decide (0 ≤ ∑ x : Fin l × Fin l,
    crossCoeff α (r e) (child e.val.1) (child e.val.2) true true x * y (Sum.inr (e,x)))
  fun i => if bestOrientation v i.1 then child i.1 i.2 else !(child i.1 i.2)

theorem estimateChildren_measurable {b l : ℕ} (α : ℝ)
    (r : LocalEdge b → Fin l × Fin l → ℝ)
    (est : (LocalEdge l → ℝ) → Spin (Fin l)) (he : Measurable est) :
    Measurable (estimateChildren α r est) := by
  let child (i : Fin b) (y : SplitEdge b l → ℝ) := est (fun e => y (Sum.inl (i,e)))
  have hc (i : Fin b) : Measurable (child i) :=
    he.comp (measurable_pi_lambda _ (fun e => measurable_pi_apply (Sum.inl (i,e))))
  let vote (y : SplitEdge b l → ℝ) (e : LocalEdge b) := decide (0 ≤ ∑ x : Fin l × Fin l,
    crossCoeff α (r e) (child e.val.1 y) (child e.val.2 y) true true x * y (Sum.inr (e,x)))
  have hv : Measurable vote := by
    apply measurable_pi_lambda
    intro e
    change Measurable (fun y : SplitEdge b l → ℝ => if 0 ≤ ∑ x : Fin l × Fin l, crossCoeff α (r e) (child e.val.1 y) (child e.val.2 y) true true x * y (Sum.inr (e,x)) then true else false)
    apply Measurable.ite _ measurable_const measurable_const
    apply measurableSet_le measurable_const
    apply Finset.measurable_sum _
    intro x _
    exact (((measurable_of_finite _ : Measurable (fun p : Spin (Fin l) × Spin (Fin l) =>
      crossCoeff α (r e) p.1 p.2 true true x)).comp ((hc e.val.1).prodMk (hc e.val.2))).mul
      (measurable_pi_apply (Sum.inr (e,x))))
  apply measurable_pi_lambda
  intro i
  exact (measurable_of_finite _ : Measurable (fun a : Bool × Bool => if a.1 then a.2 else !a.2)).comp
    (((measurable_of_finite _ : Measurable (fun v : LocalEdge b → Bool => bestOrientation v i.1)).comp hv).prodMk
      ((measurable_pi_apply i.2).comp (hc i.1)))

#print axioms estimateChildren_measurable
end NishimoriOrder

namespace NishimoriOrder

def crossDistance {b l : ℕ} (e : LocalEdge b) (p : Fin l × Fin l) : ℝ :=
  ((finProdFinEquiv (e.val.2,p.2)).val:ℝ) - ((finProdFinEquiv (e.val.1,p.1)).val:ℝ)

theorem crossDistance_bounds {b l : ℕ} (e : LocalEdge b) (p : Fin l × Fin l) :
    0 < crossDistance e p ∧ crossDistance e p ≤ (b*l : ℕ) := by
  unfold crossDistance
  have h := (block_flat_lt (e.val.1,p.1) (e.val.2,p.2)).2 (Or.inl e.property)
  have h₁ : ((finProdFinEquiv (e.val.1,p.1)).val:ℝ) < ((finProdFinEquiv (e.val.2,p.2)).val:ℝ) := by
    exact_mod_cast h
  have h₂ : ((finProdFinEquiv (e.val.2,p.2)).val:ℝ) < ((b*l : ℕ):ℝ) := by
    exact_mod_cast (finProdFinEquiv (e.val.2,p.2)).isLt
  constructor
  · linarith
  · have h₃ : (0:ℝ) ≤ ((finProdFinEquiv (e.val.1,p.1)).val:ℝ) := Nat.cast_nonneg _
    linarith

def blockEstimator (α : ℝ) : (k : ℕ) → (LocalEdge (length k) → ℝ) → Spin (Fin (length k))
  | 0 => fun _ _ => true
  | k+1 => fun y i =>
      estimateChildren α crossDistance (blockEstimator α k)
        (fun e => y ((splitActualEdges (branching k) (length k)).symm e)) (finProdFinEquiv.symm i)

theorem blockEstimator_measurable (α : ℝ) (k : ℕ) : Measurable (blockEstimator α k) := by
  induction k with
  | zero => exact measurable_const
  | succ k IH =>
    apply measurable_pi_lambda
    intro i
    exact (measurable_pi_apply (finProdFinEquiv.symm i)).comp
      ((estimateChildren_measurable α crossDistance _ IH).comp
        (measurable_pi_lambda _ (fun e => measurable_pi_apply ((splitActualEdges (branching k) (length k)).symm e))))

#print axioms blockEstimator_measurable
end NishimoriOrder
