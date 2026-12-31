import KlingerWalkerEscape
noncomputable section
open Set MeasureTheory Classical Filter
open scoped BigOperators ENNReal Topology
namespace PushyBethe

def walkVisit (b : ℕ) (W : Set Address) (c : WalkConvention) (a x : Address) (n : ℕ) :
    Set (ℕ→WalkerSeed b) := {w | walkRun b W c n a w=x}

def lastRootVisit (b : ℕ) (W : Set Address) (c : WalkConvention) (a : Address) (n : ℕ) :
    Set (ℕ→WalkerSeed b) :=
  walkShiftEvent b W c (fun x=>if x=[] then noReturnForever b W c else ∅) n a

theorem lastRootVisit_path (b : ℕ) (W : Set Address) (c : WalkConvention) (a : Address) (n : ℕ)
    (w : ℕ→WalkerSeed b) :
    w∈lastRootVisit b W c a n ↔ walkRun b W c n a w=[] ∧ ∀ j>n,walkRun b W c j a w≠[] := by
  unfold lastRootVisit walkShiftEvent
  simp only [mem_setOf_eq]
  split_ifs with h
  · simp only [h,true_and,noReturnForever,mem_iInter,noReturnToRoot,mem_setOf_eq]
    constructor
    · intro hh j hj
      have hv:=hh (j-n) (j-n) le_rfl (by omega)
      have he:=walkRun_add b W c n (j-n) a w
      rw [h,show n+(j-n)=j by omega] at he
      rwa [←he] at hv
    · intro hh T i hi hip
      have he:=walkRun_add b W c n i a w
      rw [h] at he
      rw [←he]
      exact hh (n+i) (by omega)
  · simp [h]

theorem lastRootVisit_disjoint (b : ℕ) (W : Set Address) (c : WalkConvention) (a : Address) :
    Pairwise (fun i j=>Disjoint (lastRootVisit b W c a i) (lastRootVisit b W c a j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro w hi hj
  have h1:=(lastRootVisit_path b W c a i w).mp hi
  have h2:=(lastRootVisit_path b W c a j w).mp hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact h1.2 j h h2.1
  · exact h2.2 i h h1.1

theorem lastRootVisit_measurable (b : ℕ) (W : Set Address) (c : WalkConvention) (a : Address) (n : ℕ) :
    MeasurableSet (lastRootVisit b W c a n) := by
  exact walkShiftEvent_measurable _ _ _ _ (by intro x; split_ifs; exact noReturnForever_measurable _ _ _; exact MeasurableSet.empty) _ _

theorem lastRootVisit_lower (b : ℕ) (W : Set Address) (c : WalkConvention) (a : Address) (n : ℕ) :
    (walkerLaw b (noReturnForever b W c)).toReal*(walkerLaw b (walkVisit b W c a [] n)).toReal ≤
      (walkerLaw b (lastRootVisit b W c a n)).toReal := by
  let F : Address→Set (ℕ→WalkerSeed b) := fun x=>if x=[] then univ else ∅
  let G : Address→Set (ℕ→WalkerSeed b) := fun x=>if x=[] then noReturnForever b W c else ∅
  have hF : ∀ x,MeasurableSet (F x) := by intro x; dsimp [F]; split_ifs <;> simp
  have hG : ∀ x,MeasurableSet (G x) := by intro x; dsimp [G]; split_ifs; exact noReturnForever_measurable _ _ _; exact MeasurableSet.empty
  have hh:=walkShiftProb_compare b W c F G hF hG (walkerLaw b (noReturnForever b W c)).toReal (by intro x; simp [F,G]; split_ifs <;> simp) n a
  have he : walkShiftEvent b W c F n a=walkVisit b W c a [] n := by ext w; simp [walkShiftEvent,F,walkVisit]
  simpa only [walkShiftProb,he,lastRootVisit,G] using hh

theorem walkRootVisit_summable (b : ℕ) (W : Set Address) (c : WalkConvention) (a : Address)
    (h:(0:ℝ)<(walkerLaw b (noReturnForever b W c)).toReal) :
    Summable fun n=>(walkerLaw b (walkVisit b W c a [] n)).toReal := by
  have hsum : (∑' n,walkerLaw b (lastRootVisit b W c a n))≠⊤ := by
    rw [←measure_iUnion (lastRootVisit_disjoint b W c a) (lastRootVisit_measurable b W c a)]
    exact measure_ne_top _ _
  have hs:=ENNReal.summable_toReal hsum
  have hm := hs.mul_left ((walkerLaw b (noReturnForever b W c)).toReal)⁻¹
  apply Summable.of_nonneg_of_le (fun n=>ENNReal.toReal_nonneg) _ hm
  intro n
  have hh:=lastRootVisit_lower b W c a n
  rw [←div_eq_inv_mul]
  exact (le_div_iff₀ h).mpr (by linarith only [hh])

#print axioms lastRootVisit_lower
#print axioms walkRootVisit_summable
end PushyBethe
