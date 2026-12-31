import KlingerRouteJoint
noncomputable section
open Set MeasureTheory Classical
open scoped BigOperators ENNReal
namespace PushyBethe
variable {b : ℕ} {σ : Type*} [MeasurableSpace σ]

def parameterWalker (W : σ→Set Address) (c : WalkConvention) (n : ℕ)
    (ω : σ×WalkerField b) : Address := walkRun b (W ω.1) c n [] ω.2

theorem parameter_feasibleNeighbors_measurable (W : σ→Set Address) (hW:∀ y,MeasurableSet {ω | y∈W ω}) (a : Address) (F : Finset Address) :
    MeasurableSet {ω : σ | feasibleNeighbors b (W ω) a=F} := by
  have he : {ω : σ | feasibleNeighbors b (W ω) a=F}=
      ⋂ y : Address, if y∈F then {ω | y∈feasibleNeighbors b (W ω) a}
        else {ω | y∈feasibleNeighbors b (W ω) a}ᶜ := by
    ext ω
    simp only [mem_setOf_eq,mem_iInter]
    constructor
    · intro h y; split_ifs <;> simp_all
    · intro h
      ext y
      specialize h y
      split_ifs at h with hy <;> simp_all
  rw [he]
  apply MeasurableSet.iInter
  intro y
  have hm : MeasurableSet {ω : σ | y∈feasibleNeighbors b (W ω) a} := by
    by_cases hy:y∈treeNeighbors b a
    · simpa [feasibleNeighbors,hy] using hW y
    · simp [feasibleNeighbors,hy]
  split_ifs; exact hm; exact hm.compl

theorem parameter_walkNext_measurable (W : σ→Set Address) (hW:∀ y,MeasurableSet {ω | y∈W ω}) (c : WalkConvention) (a x : Address)
    (u : WalkerSeed b) :
    MeasurableSet {ω : σ | walkNext b (W ω) c a u=x} := by
  let S:Finset (Finset Address):=(treeNeighbors b a).powerset
  have he : {ω : σ | walkNext b (W ω) c a u=x} =
      ⋃ F : S, if walkNext b (↑F.val : Set Address) c a u=x then
        {ω | feasibleNeighbors b (W ω) a=F.val} else ∅ := by
    ext ω
    simp only [mem_setOf_eq,mem_iUnion]
    let F:=feasibleNeighbors b (W ω) a
    have hF:F∈S := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have heq (G : S) : feasibleNeighbors b (↑G.val : Set Address) a=G.val := by
      ext y; simp only [feasibleNeighbors,Finset.mem_filter,Finset.mem_coe]
      exact ⟨And.right,fun h=>⟨Finset.mem_powerset.mp G.property h,h⟩⟩
    constructor
    · intro h
      refine ⟨⟨F,hF⟩,?_⟩
      have hh :=walkNext_feasible_congr b (W ω) (↑F:Set Address) c a (heq ⟨F,hF⟩).symm u
      rw [←hh,if_pos h]; rfl
    · rintro ⟨G,hG⟩
      split_ifs at hG with hg
      · rw [walkNext_feasible_congr b (W ω) (↑G.val:Set Address) c a
          ((show F=G.val from hG).trans (heq G).symm) u]
        exact hg
      · exact False.elim hG
  rw [he]
  exact MeasurableSet.iUnion fun F=>by split_ifs; exact parameter_feasibleNeighbors_measurable W hW a F.val; exact MeasurableSet.empty

theorem parameter_walker_measurable (W : σ→Set Address) (hW:∀ y,MeasurableSet {ω | y∈W ω}) (c : WalkConvention) (n : ℕ) (x : Address) :
    MeasurableSet {ω : σ×WalkerField b | parameterWalker W c n ω=x} := by
  induction n generalizing x with
  | zero => simp [parameterWalker,walkRun]
  | succ n ih =>
    have he : {ω : σ×WalkerField b | parameterWalker W c (n+1) ω=x} =
      ⋃ a : Address, ⋃ u : WalkerSeed b,
        {ω | parameterWalker W c n ω=a} ∩ ({ω : σ |
          walkNext b (W ω) c a u=x} ×ˢ {w : WalkerField b | w n=u}) := by
      ext ω; simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_prod]
      change walkRun b (W ω.1) c (n+1) [] ω.2=x ↔ _
      rw [walkRun_succ_end]
      constructor
      · intro h; exact ⟨parameterWalker W c n ω,ω.2 n,rfl,h,rfl⟩
      · rintro ⟨a,u,ha,hx,hu⟩
        change walkRun b _ c n [] ω.2=a at ha
        rw [ha,hu]; exact hx
    rw [he]
    exact MeasurableSet.iUnion fun a=>MeasurableSet.iUnion fun u=>
      (ih a).inter ((parameter_walkNext_measurable W hW c a x u).prod ((measurableSet_singleton u).preimage (measurable_pi_apply n)))

#print axioms parameter_walker_measurable
end PushyBethe
