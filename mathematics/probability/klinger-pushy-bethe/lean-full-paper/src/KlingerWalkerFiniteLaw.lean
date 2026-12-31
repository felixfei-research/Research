import KlingerWalkerEscapeLaw
noncomputable section
open Set MeasureTheory Classical Filter
open scoped BigOperators ENNReal NNReal Topology
namespace PushyBethe
variable {b k : ℕ}

def actualRange (hb : 0<b) (r : LocalRoute b k) (c : WalkConvention) (ω : SiteField×WalkerField b) : Set Address :=
  range (fun n=>actualWalker hb r c n ω)

def actualFiniteRangeSize (hb : 0<b) (r : LocalRoute b k) (c : WalkConvention) (m : ℕ) :
    Set (SiteField×WalkerField b) := {ω | ∃ S : Finset Address,S.card=m+1 ∧ actualRange hb r c ω=↑S}

theorem actualRangeEq_measurable (hb : 0<b) (r : LocalRoute b k) (c : WalkConvention) (S : Finset Address) :
    MeasurableSet {ω : SiteField×WalkerField b | actualRange hb r c ω=↑S} := by
  have he : {ω : SiteField×WalkerField b | actualRange hb r c ω=↑S} =
      ⋂ x : Address, if x∈S then (⋃ n : ℕ,{ω | actualWalker hb r c n ω=x})
        else (⋃ n : ℕ,{ω | actualWalker hb r c n ω=x})ᶜ := by
    ext ω
    simp only [mem_iInter,mem_setOf_eq]
    constructor
    · intro h x
      have hh := Set.ext_iff.mp h x
      simp only [actualRange,mem_range,Finset.mem_coe] at hh
      split_ifs with hx
      · rw [mem_iUnion]; exact hh.mpr hx
      · rw [mem_compl_iff,mem_iUnion]; exact fun h=>hx (hh.mp h)
    · intro h
      ext x
      simp only [actualRange,mem_range,Finset.mem_coe]
      specialize h x
      split_ifs at h with hx
      · exact ⟨fun _=>hx,fun _=>by rw [mem_iUnion] at h; exact h⟩
      · refine ⟨fun hh=>False.elim (h (mem_iUnion.mpr hh)),fun hh=>False.elim (hx hh)⟩
  rw [he]
  apply MeasurableSet.iInter
  intro x
  split_ifs
  · exact MeasurableSet.iUnion fun n=>actualWalker_measurable hb r c n x
  · exact (MeasurableSet.iUnion fun n=>actualWalker_measurable hb r c n x).compl

theorem actualFiniteRangeSize_measurable (hb : 0<b) (r : LocalRoute b k) (c : WalkConvention) (m : ℕ) :
    MeasurableSet (actualFiniteRangeSize hb r c m) := by
  have he : actualFiniteRangeSize hb r c m=⋃ S : Finset Address,if S.card=m+1 then
      {ω | actualRange hb r c ω=↑S} else ∅ := by
    ext ω
    simp only [actualFiniteRangeSize,mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨S,hc,he⟩; refine ⟨S,?_⟩; rw [if_pos hc]; exact he
    · rintro ⟨S,hS⟩
      split_ifs at hS with h
      · exact ⟨S,h,hS⟩
      · exact False.elim hS
  rw [he]
  exact MeasurableSet.iUnion fun S=>by split_ifs; exact actualRangeEq_measurable hb r c S; exact MeasurableSet.empty

theorem stop_iff_finite_card (hb : 0<b) (r : LocalRoute b k) (ω : SiteField) (m : ℕ) :
    ω∈physicalSearchStop hb r.toPolicy m ↔
      ∃ S : Finset Address,S.card=m+1 ∧ actualWalkable hb r.toPolicy ω=↑S := by
  have hforward : ∀ n,ω∈physicalSearchStop hb r.toPolicy n →
      ∃ S : Finset Address,S.card=n+1 ∧ actualWalkable hb r.toPolicy ω=↑S := by
    intro n hn
    let S:=(physicalSearchRun hb r.toPolicy ω n).geo.visitedWithRoot
    refine ⟨S,?_,actualWalkable_finite_on_stop hb r.toPolicy ω n hn.1⟩
    have hne : []∉(physicalSearchRun hb r.toPolicy ω n).geo.visited :=
      fun h=>physicalRun_nonroot hb r ω n [] h rfl
    change (insert [] (physicalSearchRun hb r.toPolicy ω n).geo.visited).card=n+1
    rw [Finset.card_insert_of_notMem hne,physicalRun_visited_card_active hb r.toPolicy ω n hn.2]
  constructor
  · exact hforward m
  · rintro ⟨S,hS,he⟩
    have hf:ω∈physicalFiniteTree hb r := by change (actualWalkable hb r.toPolicy ω).Finite; rw [he]; exact Finset.finite_toSet _
    obtain ⟨n,hn⟩:=(finite_tree_stop_iff hb r ω).mp hf
    obtain ⟨T,hT,heT⟩:=hforward n hn
    have hST:S=T := Finset.coe_inj.mp (he.symm.trans heT)
    rw [hST,hT] at hS
    rwa [show m=n by omega]

theorem physicalSearchStop_measurable (hb : 0<b) (r : LocalRoute b k) (m : ℕ) :
    MeasurableSet (physicalSearchStop hb r.toPolicy m) := by
  have he : physicalSearchStop hb r.toPolicy m =
      ⋃ S : Finset Address,if S.card=m+1 then {ω | actualWalkable hb r.toPolicy ω=↑S} else ∅ := by
    ext ω; rw [stop_iff_finite_card,mem_iUnion]
    constructor
    · rintro ⟨S,hc,he⟩; refine ⟨S,?_⟩; rw [if_pos hc]; exact he
    · rintro ⟨S,hS⟩; split_ifs at hS with h; exact ⟨S,h,hS⟩; exact False.elim hS
  rw [he]
  apply MeasurableSet.iUnion
  intro S
  split_ifs
  · have he : {ω : SiteField | actualWalkable hb r.toPolicy ω=↑S} =
        ⋂ x : Address,if x∈S then {ω | x∈actualWalkable hb r.toPolicy ω}
          else {ω | x∈actualWalkable hb r.toPolicy ω}ᶜ := by
      ext ω; simp only [mem_setOf_eq,mem_iInter]
      constructor
      · intro h x; split_ifs <;> simp_all
      · intro h; ext x; specialize h x; split_ifs at h <;> simp_all
    rw [he]
    exact MeasurableSet.iInter fun x=>by split_ifs; exact actualWalkable_mem_measurable hb r.toPolicy x; exact (actualWalkable_mem_measurable hb r.toPolicy x).compl
  · exact MeasurableSet.empty

#print axioms stop_iff_finite_card
#print axioms actualFiniteRangeSize_measurable
end PushyBethe
