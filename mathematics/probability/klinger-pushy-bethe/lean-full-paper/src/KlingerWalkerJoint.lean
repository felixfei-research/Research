import KlingerWalkerFinite
noncomputable section
open Set MeasureTheory Classical Filter
open scoped BigOperators ENNReal Topology
namespace PushyBethe
variable {b k : ℕ}

abbrev SiteField := Address ⊕ ℕ→Bool
abbrev WalkerField (b : ℕ) := ℕ→WalkerSeed b

def actualWalker (hb : 0<b) (r : LocalRoute b k) (c : WalkConvention) (n : ℕ)
    (ω : SiteField×WalkerField b) : Address :=
  walkRun b (actualWalkable hb r.toPolicy ω.1) c n [] ω.2

theorem walkNext_feasible_congr (b : ℕ) (W V : Set Address) (c : WalkConvention) (a : Address)
    (h:feasibleNeighbors b W a=feasibleNeighbors b V a) (u : WalkerSeed b) :
    walkNext b W c a u=walkNext b V c a u := by
  have hF:proposalSet b W c a=proposalSet b V c a := by
    cases c <;> simp [proposalSet,h]
  have hc : chooseProposal b W c a u=chooseProposal b V c a u := by
    let cf (F : Finset Address) (h:0<F.card) :=
      let e : {x // x∈F} ≃ Fin F.card := Fintype.equivFinOfCardEq (by simp)
      (e.symm (uniformIndex h u)).val
    have hh (F G : Finset Address) (h:F=G) (hp:0<F.card) (hq:0<G.card) : cf F hp=cf G hq := by subst G; rfl
    exact hh _ _ hF _ _
  simp only [walkNext,h,hc]

theorem feasibleNeighbors_measurable (hb : 0<b) (r : LocalRoute b k) (a : Address) (F : Finset Address) :
    MeasurableSet {ω : SiteField | feasibleNeighbors b (actualWalkable hb r.toPolicy ω) a=F} := by
  have he : {ω : SiteField | feasibleNeighbors b (actualWalkable hb r.toPolicy ω) a=F}=
      ⋂ y : Address, if y∈F then {ω | y∈feasibleNeighbors b (actualWalkable hb r.toPolicy ω) a}
        else {ω | y∈feasibleNeighbors b (actualWalkable hb r.toPolicy ω) a}ᶜ := by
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
  have hm : MeasurableSet {ω : SiteField | y∈feasibleNeighbors b (actualWalkable hb r.toPolicy ω) a} := by
    by_cases hy:y∈treeNeighbors b a
    · simpa [feasibleNeighbors,hy] using actualWalkable_mem_measurable hb r.toPolicy y
    · simp [feasibleNeighbors,hy]
  split_ifs; exact hm; exact hm.compl

theorem walkNext_joint_measurable (hb : 0<b) (r : LocalRoute b k) (c : WalkConvention) (a x : Address)
    (u : WalkerSeed b) :
    MeasurableSet {ω : SiteField | walkNext b (actualWalkable hb r.toPolicy ω) c a u=x} := by
  let S:Finset (Finset Address):=(treeNeighbors b a).powerset
  have he : {ω : SiteField | walkNext b (actualWalkable hb r.toPolicy ω) c a u=x} =
      ⋃ F : S, if walkNext b (↑F.val : Set Address) c a u=x then
        {ω | feasibleNeighbors b (actualWalkable hb r.toPolicy ω) a=F.val} else ∅ := by
    ext ω
    simp only [mem_setOf_eq,mem_iUnion]
    let F:=feasibleNeighbors b (actualWalkable hb r.toPolicy ω) a
    have hF:F∈S := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have heq (G : S) : feasibleNeighbors b (↑G.val : Set Address) a=G.val := by
      ext y; simp only [feasibleNeighbors,Finset.mem_filter,Finset.mem_coe]
      exact ⟨And.right,fun h=>⟨Finset.mem_powerset.mp G.property h,h⟩⟩
    constructor
    · intro h
      refine ⟨⟨F,hF⟩,?_⟩
      have hh :=walkNext_feasible_congr b (actualWalkable hb r.toPolicy ω) (↑F:Set Address) c a (heq ⟨F,hF⟩).symm u
      rw [←hh,if_pos h]; rfl
    · rintro ⟨G,hG⟩
      split_ifs at hG with hg
      · rw [walkNext_feasible_congr b (actualWalkable hb r.toPolicy ω) (↑G.val:Set Address) c a
          ((show F=G.val from hG).trans (heq G).symm) u]
        exact hg
      · exact False.elim hG
  rw [he]
  exact MeasurableSet.iUnion fun F=>by split_ifs; exact feasibleNeighbors_measurable hb r a F.val; exact MeasurableSet.empty

theorem actualWalker_measurable (hb : 0<b) (r : LocalRoute b k) (c : WalkConvention) (n : ℕ) (x : Address) :
    MeasurableSet {ω : SiteField×WalkerField b | actualWalker hb r c n ω=x} := by
  induction n generalizing x with
  | zero => simp [actualWalker,walkRun]
  | succ n ih =>
    have he : {ω : SiteField×WalkerField b | actualWalker hb r c (n+1) ω=x} =
      ⋃ a : Address, ⋃ u : WalkerSeed b,
        {ω | actualWalker hb r c n ω=a} ∩ ({ω : SiteField |
          walkNext b (actualWalkable hb r.toPolicy ω) c a u=x} ×ˢ {w : WalkerField b | w n=u}) := by
      ext ω; simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_prod]
      change walkRun b (actualWalkable hb r.toPolicy ω.1) c (n+1) [] ω.2=x ↔ _
      rw [walkRun_succ_end]
      constructor
      · intro h; exact ⟨actualWalker hb r c n ω,ω.2 n,rfl,h,rfl⟩
      · rintro ⟨a,u,ha,hx,hu⟩
        change walkRun b _ c n [] ω.2=a at ha
        rw [ha,hu]; exact hx
    rw [he]
    exact MeasurableSet.iUnion fun a=>MeasurableSet.iUnion fun u=>
      (ih a).inter ((walkNext_joint_measurable hb r c a x u).prod ((measurableSet_singleton u).preimage (measurable_pi_apply n)))

#print axioms actualWalker_measurable
end PushyBethe
