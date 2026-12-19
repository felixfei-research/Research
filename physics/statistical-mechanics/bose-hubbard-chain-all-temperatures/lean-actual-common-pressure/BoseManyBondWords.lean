import BoseManyBondTensor

open MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.Operator
noncomputable section
namespace BoseTransfer
open Classical
set_option maxHeartbeats 6100000

structure LatticeEvent (E : Type*) where
  time : ℝ
  edge : E
  plus : Bool

variable {E : Type*} {L Q : ℕ}

def globalLatticeWord (σ : PhysicalEndpoints E L) (β U μ J : ℝ) (T t : ℝ) :
    List (LatticeEvent E) → LatticeMatrix L Q
  | [] => matExp ((-β) • BoseWinding.onsite U μ) (T-t)
  | e::es => globalLatticeWord σ β U μ J T e.time es * physicalBondHop σ β J e.edge e.plus *
      matExp ((-β) • BoseWinding.onsite U μ) (e.time-t)

def localExtendedWord (σ : PhysicalEndpoints E L) (β U μ J : ℝ) (T t : ℝ)
    (x : Fin L) : List (LatticeEvent E) → Mat (SiteConfig Q)
  | [] => factor Q β U μ (T-t)
  | e::es => localExtendedWord σ β U μ J T e.time x es * localBondMark σ β J e.edge e.plus x *
      factor Q β U μ (e.time-t)

theorem globalLatticeWord_tensor (σ : PhysicalEndpoints E L) (β U μ J : ℝ)
    (hβJ : 0 ≤ β*J) (T t : ℝ) (es : List (LatticeEvent E)) :
    (globalLatticeWord (Q:=Q) σ β U μ J T t es) =
      manySiteTensor (fun x => localExtendedWord σ β U μ J T t x es) := by
  induction es generalizing t with
  | nil => exact lattice_factor_tensor β U μ (T-t)
  | cons e es ih =>
    simp only [globalLatticeWord,localExtendedWord,ih,← localBondMark_tensor σ β J hβJ,
      lattice_factor_tensor,manySiteTensor_mul]

def latticeEventAt (σ : PhysicalEndpoints E L) (x : Fin L) (e : LatticeEvent E) : Option Event :=
  if x = σ.left e.edge then some ⟨e.time,false,e.plus⟩
  else if x = σ.right e.edge then some ⟨e.time,true,e.plus⟩
  else none

lemma siteFactor_time_add (Q : ℕ) (β U μ t s : ℝ) :
    factor Q β U μ t * factor Q β U μ s = factor Q β U μ (t+s) := by
  unfold factor
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← Real.exp_add]
  congr 1
  ring

lemma localExtendedWord_factor_shift (σ : PhysicalEndpoints E L) (β U μ J : ℝ)
    (T t s : ℝ) (x : Fin L) (es : List (LatticeEvent E)) :
    (localExtendedWord (Q:=Q) σ β U μ J T t x es) * factor Q β U μ (t-s) =
      localExtendedWord σ β U μ J T s x es := by
  cases es with
  | nil =>
    change factor Q β U μ (T-t) * factor Q β U μ (t-s) = factor Q β U μ (T-s)
    rw [siteFactor_time_add,sub_add_sub_cancel]
  | cons e es =>
    simp only [localExtendedWord,mul_assoc,siteFactor_time_add,sub_add_sub_cancel]

theorem localExtendedWord_eq_original_word (σ : PhysicalEndpoints E L) (β U μ J : ℝ)
    (t : ℝ) (x : Fin L) (es : List (LatticeEvent E)) :
    localExtendedWord (Q:=Q) σ β U μ J 1 t x es =
      word Q β U μ J t (es.filterMap (latticeEventAt σ x)) := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    rw [List.filterMap_cons]
    by_cases h : x = σ.left e.edge
    · subst x
      cases hp : e.plus <;> simp [latticeEventAt,localExtendedWord,localBondMark,ih,word,Event.up,hp]
    · by_cases h' : x = σ.right e.edge
      · subst x
        cases hp : e.plus <;> simp [latticeEventAt,localExtendedWord,localBondMark,
          ih,word,Event.up,hp,(σ.distinct _).symm]
      · simp only [latticeEventAt,h,h',if_false,localExtendedWord,localBondMark,mul_one]
        rw [localExtendedWord_factor_shift,ih]

theorem globalLatticeWord_trace_pathKernels (σ : PhysicalEndpoints E L) (β U μ J : ℝ)
    (hβJ : 0 ≤ β*J) (es : List (LatticeEvent E)) :
    (globalLatticeWord (Q:=Q) σ β U μ J 1 0 es).trace =
      ∏ x, pathKernel Q β U μ J (es.filterMap (latticeEventAt σ x)) := by
  rw [globalLatticeWord_tensor σ β U μ J hβJ,manySiteTensor_trace]
  simp_rw [localExtendedWord_eq_original_word,pathKernel]

theorem globalLatticeWord_append (σ : PhysicalEndpoints E L) (β U μ J : ℝ)
    (T t : ℝ) (es : List (LatticeEvent E)) (e : LatticeEvent E) :
    globalLatticeWord (Q:=Q) σ β U μ J T t (es++[e]) =
      matExp ((-β) • BoseWinding.onsite U μ) (T-e.time) *
        physicalBondHop σ β J e.edge e.plus * globalLatticeWord σ β U μ J e.time t es := by
  induction es generalizing t with
  | nil => rfl
  | cons e' es ih => simp only [List.cons_append,globalLatticeWord,ih,mul_assoc]

def latticeEventTuple (n : ℕ) (x : Times n) (d : Fin n → E × Bool) : List (LatticeEvent E) :=
  List.ofFn (fun i => ⟨x i,(d i).1,(d i).2⟩)

theorem edgeMarked_eq_globalLatticeWord (σ : PhysicalEndpoints E L) (β U μ J : ℝ)
    (n : ℕ) (T : ℝ) (x : Times n) (d : Fin n → E × Bool) :
    edgeMarkedTimeWord ((-β) • (BoseWinding.onsite U μ : LatticeMatrix L Q))
      (fun b => physicalBondHop σ β J b.1 b.2) n T x d =
      globalLatticeWord σ β U μ J T 0 (latticeEventTuple n x d) := by
  induction n generalizing T with
  | zero => simp [edgeMarkedTimeWord,globalLatticeWord,latticeEventTuple]
  | succ n ih =>
    unfold latticeEventTuple
    rw [List.ofFn_succ_last,globalLatticeWord_append,edgeMarkedTimeWord,ih]
    rfl

#print axioms globalLatticeWord_trace_pathKernels
#print axioms edgeMarked_eq_globalLatticeWord
end BoseTransfer
