import LyonsDevelopment
import Mathlib.Analysis.Normed.Lp.PiLp
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators
noncomputable section
namespace LyonsTransport
/-- Euclidean norm of the coordinate vector, not the sup norm. -/
def vectNorm {d : ℕ} (x : Fin d → ℝ) : ℝ := ‖WithLp.toLp 2 x‖

theorem coord_le_vectNorm {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    ‖x i‖ ≤ vectNorm x := by
  unfold vectNorm
  exact PiLp.norm_apply_le (WithLp.toLp 2 x) i

def pureLevel {d n : ℕ} (x : Fin n → Fin d → ℝ) (w : Fin n → Fin d) : ℝ :=
  ∏ i, x i (w i)

def simpleCost {d n : ℕ} (x : Fin n → Fin d → ℝ) : ℝ :=
  ∏ i, vectNorm (x i)

/-- Finite rank-one expansion, with the scalar borne separately so level zero is included. -/
def expansion {d n : ℕ} (f : Finset (Fin n → Fin d)) (l : List (ℝ × (Fin n → Fin d → ℝ)))
    (q : (Fin n → Fin d) → ℝ) : Prop :=
  ∀ w ∈ f, q w = (l.map fun (c,x) => c*pureLevel x w).sum

def expansionCost {d n : ℕ} (l : List (ℝ × (Fin n → Fin d → ℝ))) : ℝ :=
  (l.map fun (c,x) => ‖c‖*simpleCost x).sum

theorem simple_cost_nonneg {d n : ℕ} (x : Fin n → Fin d → ℝ) : 0 ≤ simpleCost x :=
  Finset.prod_nonneg (fun _ _ => norm_nonneg _)

theorem expansionCost_nonneg {d n : ℕ}
    (l : List (ℝ × (Fin n → Fin d → ℝ))) : 0 ≤ expansionCost l := by
  induction l with
  | nil => simp [expansionCost]
  | cons t l ih =>
    rcases t with ⟨c,x⟩
    exact add_nonneg (mul_nonneg (norm_nonneg _) (simple_cost_nonneg x)) ih

theorem norm_pure_le {d n : ℕ} (x : Fin n → Fin d → ℝ) (w : Fin n → Fin d) :
    ‖pureLevel x w‖ ≤ simpleCost x := by
  rw [pureLevel,simpleCost,norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => coord_le_vectNorm _ _

theorem expansion_eval_le {d n : ℕ}
    (l : List (ℝ × (Fin n → Fin d → ℝ))) (w : Fin n → Fin d) :
    ‖(l.map fun (c,x) => c*pureLevel x w).sum‖ ≤ expansionCost l := by
  induction l with
  | nil => simp [expansionCost]
  | cons z l ih =>
    rcases z with ⟨c,x⟩
    simp only [List.map_cons,List.sum_cons,expansionCost]
    exact (norm_add_le _ _).trans (add_le_add
      (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_pure_le x w) (norm_nonneg _)) ih)

def projCosts {d n : ℕ} (q : (Fin n → Fin d) → ℝ) : Set ℝ :=
  {t | ∃ l, expansion Finset.univ l q ∧ expansionCost l = t}

def projLevel {d n : ℕ} (q : (Fin n → Fin d) → ℝ) : ℝ := sInf (projCosts q)

def coordBasis {d : ℕ} (i : Fin d) (j : Fin d) : ℝ := if j = i then 1 else 0

theorem pure_coordBasis {d n : ℕ} (w v : Fin n → Fin d) :
    pureLevel (fun i => coordBasis (w i)) v = if v = w then 1 else 0 := by
  classical
  by_cases h : v = w
  · subst v; simp [pureLevel,coordBasis]
  · rw [if_neg h]
    have he : ∃ i, v i ≠ w i := by simpa [funext_iff,not_forall] using h
    obtain ⟨i,hi⟩ := he
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [coordBasis,hi]

theorem vectNorm_coordBasis {d : ℕ} (i : Fin d) : vectNorm (coordBasis i) = 1 := by
  rw [vectNorm,PiLp.norm_eq_of_L2]
  simp [coordBasis]

theorem canonical_cost {d n : ℕ} (q : (Fin n → Fin d) → ℝ) :
    (∑ w, ‖q w‖) ∈ projCosts q := by
  classical
  let f := (Finset.univ : Finset (Fin n → Fin d))
  let L := f.toList.map fun w => (q w, fun i => coordBasis (w i))
  refine ⟨L, ?_, ?_⟩
  · intro w hw
    simp only [L,List.map_map,Function.comp_def,pure_coordBasis,Finset.sum_map_toList]
    simp [f,mul_ite]
  · simp only [L,expansionCost,List.map_map,Function.comp_def,simpleCost,
      vectNorm_coordBasis,Finset.prod_const_one,mul_one,Finset.sum_map_toList]
    rfl

theorem projective_coord_comparison {d n : ℕ} (q : (Fin n → Fin d) → ℝ) :
    0 ≤ projLevel q ∧ projLevel q ≤ (∑ w, ‖q w‖) ∧
      (∑ w, ‖q w‖) ≤ (d:ℝ)^n * projLevel q := by
  have hB : BddBelow (projCosts q) := ⟨0,by rintro _ ⟨l,_,rfl⟩; exact expansionCost_nonneg l⟩
  have hP : (projCosts q).Nonempty := ⟨_,canonical_cost q⟩
  refine ⟨le_csInf hP (by rintro _ ⟨l,_,rfl⟩; exact expansionCost_nonneg l), csInf_le hB (canonical_cost q),?_⟩
  calc
    _ ≤ ∑ w : Fin n → Fin d, projLevel q := Finset.sum_le_sum fun w _ =>
      le_csInf hP (by
        rintro _ ⟨l,hl,rfl⟩
        rw [hl w (Finset.mem_univ w)]
        exact expansion_eval_le l w)
    _ = _ := by simp [Fintype.card_fun]

theorem entireWords_iff_projective {d : ℕ} (q : List (Fin d) → ℝ) :
    entireWords q ↔ ∀ R : ℝ, 0 ≤ R →
      Summable fun n => projLevel (fun w : Fin n → Fin d => q (List.ofFn w)) * R^n := by
  have hh (n : ℕ) := projective_coord_comparison (fun w : Fin n → Fin d => q (List.ofFn w))
  constructor
  · intro h R hR
    exact (h R hR).of_nonneg_of_le
      (fun n => mul_nonneg (hh n).1 (pow_nonneg hR _))
      (fun n => mul_le_mul_of_nonneg_right (hh n).2.1 (pow_nonneg hR _))
  · intro h R hR
    refine (h (d*R) (mul_nonneg (Nat.cast_nonneg _) hR)).of_nonneg_of_le
      (fun n => mul_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (pow_nonneg hR _)) ?_
    intro n
    convert mul_le_mul_of_nonneg_right (hh n).2.2 (pow_nonneg hR n) using 1
    rw [mul_pow]
    ring

#print axioms entireWords_iff_projective
