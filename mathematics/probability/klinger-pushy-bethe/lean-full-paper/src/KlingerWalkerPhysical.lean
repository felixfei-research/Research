import KlingerWalkerRangeLaw
noncomputable section
open Set MeasureTheory Classical Filter
open scoped BigOperators ENNReal NNReal Topology
namespace PushyBethe
variable {b k : ℕ}

theorem physical_actualWalker_identity (hb : 0<b) (r : LocalRoute b k) (c : WalkConvention)
    (ω : SiteField) (w : WalkerField b) (n : ℕ) :
    let W:=actualWalkable hb r.toPolicy ω
    let propose:=fun t a=>chooseProposal b W c a (w t)
    (ActualWalkerState.attemptRun r ω propose n).position=actualWalker hb r c n (ω,w) := by
  let W:=actualWalkable hb r.toPolicy ω
  let propose:=fun t a=>chooseProposal b W c a (w t)
  change (ActualWalkerState.attemptRun r ω propose n).position=walkRun b W c n [] w
  rw [ActualWalkerState.physical_attempt_static_path hb r ω propose]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ActualWalkerState.staticRun,ih,walkRun_succ_end]
    have hW:=actualWalkable_rootedTree hb r ω
    have ha := walkRun_mem b W c n hW.1 w
    let a:=walkRun b W c n [] w
    have he : treeAdjacent b a (propose n a) ∧ propose n a∈W ↔ propose n a∈feasibleNeighbors b W a := by
      rw [treeAdjacent_eq_neighbors b a _ (hW.2.1 a ha),feasibleNeighbors,Finset.mem_filter]
    change (if treeAdjacent b a (propose n a) ∧ propose n a∈W then propose n a else a)=_
    rw [if_congr he rfl rfl]
    rfl

def actualFiniteRange (hb : 0<b) (r : LocalRoute b k) (c : WalkConvention) :
    Set (SiteField×WalkerField b) := {ω | (actualRange hb r c ω).Finite}

theorem actualFiniteRange_union (hb : 0<b) (r : LocalRoute b k) (c : WalkConvention) :
    actualFiniteRange hb r c=⋃ m,actualFiniteRangeSize hb r c m := by
  ext ω
  rw [mem_iUnion]
  constructor
  · intro h
    obtain ⟨S,he⟩:=Set.Finite.exists_finset_coe h
    have hn : []∈S := by
      have hh : []∈actualRange hb r c ω := ⟨0,rfl⟩
      rw [←he] at hh; exact hh
    have hp:=Finset.card_pos.mpr ⟨[],hn⟩
    exact ⟨S.card-1,S,by omega,he.symm⟩
  · rintro ⟨m,S,hS,he⟩
    change (actualRange hb r c ω).Finite
    rw [he]; exact Finset.finite_toSet _

theorem actualFiniteRangeSize_disjoint (hb : 0<b) (r : LocalRoute b k) (c : WalkConvention) :
    Pairwise (fun i j=>Disjoint (actualFiniteRangeSize hb r c i) (actualFiniteRangeSize hb r c j)) := by
  intro i j hn
  apply Set.disjoint_left.mpr
  rintro ω ⟨S,hS,hE⟩ ⟨T,hT,hE'⟩
  have he:S=T:=Finset.coe_inj.mp (hE.symm.trans hE')
  rw [he,hT] at hS
  exact hn (by omega)

theorem physicalFiniteTree_union (hb : 0<b) (r : LocalRoute b k) :
    physicalFiniteTree hb r=⋃ m,physicalSearchStop hb r.toPolicy m := by
  ext ω
  rw [mem_iUnion,finite_tree_stop_iff]

theorem physicalSearchStop_disjoint (hb : 0<b) (r : LocalRoute b k) :
    Pairwise (fun i j=>Disjoint (physicalSearchStop hb r.toPolicy i) (physicalSearchStop hb r.toPolicy j)) := by
  intro i j hn
  apply Set.disjoint_left.mpr
  intro ω hi hj
  rcases lt_or_gt_of_ne hn with h|h
  · exact (Finset.nonempty_iff_ne_empty.mp (hj.2 i h)) hi.1
  · exact (Finset.nonempty_iff_ne_empty.mp (hi.2 j h)) hj.1

theorem actual_finite_total_measure (hb : 2≤b) (r : LocalRoute b k) (c : WalkConvention)
    (p : ℝ≥0) (hp:p≤1) :
    actualWalkerLaw b p hp (actualFiniteRange (by omega) r c)=
      siteVacancyLaw (Address ⊕ ℕ) p hp (physicalFiniteTree (by omega) r) := by
  rw [actualFiniteRange_union,physicalFiniteTree_union,
    measure_iUnion (actualFiniteRangeSize_disjoint _ _ _) (actualFiniteRangeSize_measurable _ _ _),
    measure_iUnion (physicalSearchStop_disjoint _ _) (physicalSearchStop_measurable _ _)]
  simp_rw [actual_finite_range_measure hb r c p hp]

theorem actual_finite_total_probability (hb : 2≤b) (r : LocalRoute b k) (c : WalkConvention)
    (p : ℝ≥0) (hp:p≤1) :
    (actualWalkerLaw b p hp (actualFiniteRange (by omega) r c)).toReal =
      (leastVacancyRoot (b^(k+1)) p)^(VacancyMachine.initialCount b k) := by
  rw [actual_finite_total_measure hb r c p hp,actual_finite_tree_probability hb r p hp]

#print axioms physical_actualWalker_identity
#print axioms actual_finite_total_probability
end PushyBethe
