import ScottLpFunctionalRepresentation

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3

/-- Finite unions of an actual countable topological basis. -/
def scBasisUnion (b:Set (Set X))(t:Finset b):Set X:=⋃ i∈t, (i:Set X)

theorem sc_basis_union_open {b:Set (Set X)}(hb:IsTopologicalBasis b)(t:Finset b):
    IsOpen (scBasisUnion b t):=by
  unfold scBasisUnion
  exact isOpen_iUnion (fun i=>isOpen_iUnion (fun _=>hb.isOpen i.property))

/-- Every measurable finite-volume set is approximated in symmetric
difference by a finite union of countable-basis open sets of finite volume. -/
theorem sc_basis_union_measure_approx {b:Set (Set X)}(hb:IsTopologicalBasis b)
    (A:Set X)(hA:MeasurableSet A)(hfin:volume A≠⊤)(ε:ℝ≥0∞)(hε:ε≠0):
    ∃ t:Finset b,volume (scBasisUnion b t)<⊤ ∧ volume (symmDiff (scBasisUnion b t) A)<ε:=by
  classical
  have hε2:ε/2≠0:=by simp [hε]
  obtain ⟨K,hKA,hK,hAK⟩:=hA.exists_isCompact_diff_lt (μ:=volume) hfin hε2
  obtain ⟨U,hAU,hU,hUfin,hUA⟩:=hA.exists_isOpen_diff_lt (μ:=volume) hfin hε2
  let V:={s:Set X//s∈b ∧ s⊆U}
  have hcover:K⊆⋃ s:V,(s:Set X):=by
    intro x hx
    obtain ⟨s,hs,hxs,hsub⟩:=hb.exists_subset_of_mem_open (hAU (hKA hx)) hU
    exact mem_iUnion.mpr ⟨⟨s,hs,hsub⟩,hxs⟩
  obtain ⟨r,hr⟩:=hK.elim_finite_subcover (fun s:V=>(s:Set X)) (fun i=>hb.isOpen i.property.1) hcover
  let f:V→b:=fun v=>⟨v.val,v.property.1⟩
  let t:=r.image f
  have hKt:K⊆scBasisUnion b t:=by
    intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hr hx)
    obtain ⟨hir,hxi⟩:=mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨f i,mem_iUnion.mpr ⟨Finset.mem_image_of_mem f hir,hxi⟩⟩
  have htU:scBasisUnion b t⊆U:=by
    intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    obtain ⟨hit,hxi⟩:=mem_iUnion.mp hi
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hit
    exact v.property.2 hxi
  have hd1:scBasisUnion b t \ A ⊆ U \ A:=fun x hx=>⟨htU hx.1,hx.2⟩
  have hd2:A \ scBasisUnion b t⊆A \ K:=fun x hx=>⟨hx.1,fun h=>hx.2 (hKt h)⟩
  refine ⟨t,(measure_mono htU).trans_lt hUfin,?_⟩
  rw [Set.symmDiff_def]
  have H:volume ((scBasisUnion b t \ A) ∪ (A \ scBasisUnion b t))≤
      volume (U \ A)+volume (A \ K):=(measure_union_le _ _).trans (add_le_add (measure_mono hd1) (measure_mono hd2))
  by_cases htop:ε=⊤
  · subst ε
    exact H.trans_lt (ENNReal.add_lt_top.mpr ⟨hUA.trans_le le_top,hAK.trans_le le_top⟩)
  · exact H.trans_lt ((ENNReal.add_lt_add hUA hAK).trans_le (by simp))

end
end ScottKinetic
#print axioms ScottKinetic.sc_basis_union_measure_approx
