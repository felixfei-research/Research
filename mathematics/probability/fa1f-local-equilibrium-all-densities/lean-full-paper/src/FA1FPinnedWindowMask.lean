import FA1FWindowProductAverage
import FA1FRingRestricted
noncomputable section
open scoped BigOperators
namespace FA1FLine

def windowEnd (k j ℓ : ℕ) : ℕ := min k (j+ℓ+1)

def windowSites (k j ℓ : ℕ) : Finset (Fin k) :=
  tailSites k (j+1) \ tailSites k (windowEnd k j ℓ)

theorem windowEnd_bounds {k j ℓ : ℕ} (hj : j<k) :
    j+1≤windowEnd k j ℓ ∧ windowEnd k j ℓ≤k := by
  unfold windowEnd;omega

theorem windowSites_split {k j ℓ : ℕ} (hj : j<k) :
    tailSites k (j+1)=windowSites k j ℓ ∪ tailSites k (windowEnd k j ℓ) := by
  ext i
  simp only [windowSites,tailSites,Finset.mem_union,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and]
  have H := (windowEnd_bounds (ℓ:=ℓ) hj).1
  omega

theorem windowSites_disjoint (k j ℓ : ℕ) :
    Disjoint (windowSites k j ℓ) (tailSites k (windowEnd k j ℓ)) :=
  Finset.disjoint_left.mpr (fun i hi ht=>(Finset.mem_sdiff.mp hi).2 ht)

theorem windowSites_card {k j ℓ : ℕ} (h : j+ℓ<k) : (windowSites k j ℓ).card=ℓ := by
  have E : (windowSites k j ℓ).map Fin.valEmbedding=Finset.Ico (j+1) (j+ℓ+1) := by
    ext n
    simp only [Finset.mem_map,Fin.valEmbedding_apply,Finset.mem_Ico]
    constructor
    · rintro ⟨i,hi,rfl⟩
      simp only [windowSites,tailSites,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,windowEnd] at hi
      omega
    · intro hn
      have hk : n<k := by omega
      refine ⟨⟨n,hk⟩,?_,rfl⟩
      simp only [windowSites,tailSites,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,windowEnd]
      change j+1≤n ∧ ¬ min k (j+ℓ+1)≤n
      omega
  have C := congrArg Finset.card E
  rw [Finset.card_map,Nat.card_Ico] at C
  omega

def healthyIndicator (b : Bool) : ℝ := if b then 0 else 1

def windowBad (k j ℓ : ℕ) (x : Fin k→Bool) : ℝ :=
  if j+ℓ<k then coordProduct (windowSites k j ℓ) healthyIndicator x else 0

def windowBadRate (q : ℝ) (k j ℓ : ℕ) : ℝ :=
  if j+ℓ<k then (1-q)^ℓ else 0

theorem windowBad_indicator (k j ℓ : ℕ) (x : Fin k→Bool) :
    windowBad k j ℓ x=0∨windowBad k j ℓ x=1 := by
  unfold windowBad
  split
  · unfold coordProduct
    induction windowSites k j ℓ using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      cases h:x i
      · simpa only [healthyIndicator,Bool.false_eq_true,if_false,one_mul] using ih
      · simp [healthyIndicator,h]
  · simp

theorem windowBad_update_far (k j ℓ : ℕ) (i : Fin k) (hi : windowEnd k j ℓ ≤ i.val)
    (x : Fin k→Bool) (y : Bool) : windowBad k j ℓ (Function.update x i y)=windowBad k j ℓ x := by
  unfold windowBad
  split
  · apply coordProduct_update_outside
    simp [windowSites,tailSites,hi]
  · rfl

theorem windowBad_update_center {k j ℓ : ℕ} (hj : j<k) (x : Fin k→Bool) (y : Bool) :
    windowBad k j ℓ (Function.update x ⟨j,hj⟩ y)=windowBad k j ℓ x := by
  unfold windowBad
  split
  · apply coordProduct_update_outside
    simp [windowSites,tailSites]
  · rfl

theorem spinWeight_normalized (q : ℝ) : ∑ x:Bool,spinWeight q x=1 := by
  simp [Fintype.sum_bool,spinWeight]

theorem windowBad_actual_average {q : ℝ} (k j ℓ : ℕ) (hj : j<k) :
    avgOn (spinWeight q) (tailSites k (j+1)) (windowBad k j ℓ)=
      fun _=>windowBadRate q k j ℓ := by
  unfold windowBad windowBadRate
  split
  · rename_i h
    rw [windowSites_split hj,Finset.union_comm,
      avgOn_union _ _ _ (windowSites_disjoint k j ℓ).symm,
      avgOn_coordProduct _ (spinWeight_normalized q),
      windowSites_card h,avgOn_const _ (spinWeight_normalized q)]
    have E : weightedMean (spinWeight q) healthyIndicator=1-q := by
      simp [weightedMean,Fintype.sum_bool,spinWeight,healthyIndicator]
    rw [E]
  · exact avgOn_const _ (spinWeight_normalized q) _ 0

#print axioms windowBad_actual_average
#print axioms windowSites_card
#print axioms windowBad_indicator
end FA1FLine
