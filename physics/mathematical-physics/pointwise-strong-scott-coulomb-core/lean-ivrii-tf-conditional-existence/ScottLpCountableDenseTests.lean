import ScottLpCountableIndicatorApprox

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
local instance : Fact (1≤ENNReal.ofReal (5/2:ℝ)):=⟨by norm_num⟩

theorem sc_basis_indicator_neg {b:Set (Set X)}(hb:IsTopologicalBasis b)(t:scFiniteBasisUnion b)(c:ℝ):
    scBasisIndicator hb t (-c) = -scBasisIndicator hb t c:=by
  unfold scBasisIndicator
  apply Lp.ext
  filter_upwards [
    indicatorConstLp_coeFn (p:=ENNReal.ofReal (5/2:ℝ)) (hs:=(sc_basis_union_open hb t.val).measurableSet) (hμs:=t.property.ne) (c:=-c),
    indicatorConstLp_coeFn (p:=ENNReal.ofReal (5/2:ℝ)) (hs:=(sc_basis_union_open hb t.val).measurableSet) (hμs:=t.property.ne) (c:=c),
    Lp.coeFn_neg (indicatorConstLp (ENNReal.ofReal (5/2:ℝ)) (sc_basis_union_open hb t.val).measurableSet t.property.ne c)
    ] with x h1 h2 h3
  rw [h1,h3]
  simp only [Pi.neg_apply,h2]
  by_cases h:x∈scBasisUnion b t.val <;> simp [Set.indicator,h]

abbrev scRationalBasisTerm (b:Set (Set X)) := scFiniteBasisUnion b × ℚ
def scRationalTerm {b:Set (Set X)}(hb:IsTopologicalBasis b)(z:scRationalBasisTerm b):ScottDualLp:=
  scBasisIndicator hb z.1 (z.2:ℝ)
def scRationalListSum {b:Set (Set X)}(hb:IsTopologicalBasis b)(l:List (scRationalBasisTerm b)):ScottDualLp:=
  (l.map (scRationalTerm hb)).sum

theorem sc_rational_list_sum_neg {b:Set (Set X)}(hb:IsTopologicalBasis b)(l:List (scRationalBasisTerm b)):
    scRationalListSum hb (l.map (fun z=>(z.1,-z.2))) = -scRationalListSum hb l:=by
  induction l with
  | nil=>simp [scRationalListSum]
  | cons z l ih=>
    change scRationalTerm hb (z.1,-z.2)+scRationalListSum hb (l.map (fun z=>(z.1,-z.2)))=
      -(scRationalTerm hb z+scRationalListSum hb l)
    rw [ih,neg_add]
    congr 1
    unfold scRationalTerm
    rw [Rat.cast_neg,sc_basis_indicator_neg]

/-- The actual countable additive subgroup of finite rational sums of
indicators of finite-volume finite unions from the chosen countable basis. -/
def scCountableLpGroup {b:Set (Set X)}(hb:IsTopologicalBasis b):AddSubgroup ScottDualLp where
  carrier:=range (scRationalListSum hb)
  zero_mem':=⟨[],rfl⟩
  add_mem':=by
    rintro u v ⟨a,rfl⟩ ⟨c,rfl⟩
    exact ⟨a++c,by simp [scRationalListSum,List.sum_append]⟩
  neg_mem':=by
    rintro u ⟨a,rfl⟩
    exact ⟨a.map (fun z=>(z.1,-z.2)),sc_rational_list_sum_neg hb a⟩

theorem sc_countable_lp_group_countable {b:Set (Set X)}(hc:b.Countable)(hb:IsTopologicalBasis b):
    (↑(scCountableLpGroup hb):Set ScottDualLp).Countable:=by
  letI:Countable b:=hc.to_subtype
  exact Set.countable_range (scRationalListSum hb)

theorem sc_rational_basis_indicator_mem {b:Set (Set X)}(hb:IsTopologicalBasis b)(t:scFiniteBasisUnion b)(q:ℚ):
    scBasisIndicator hb t (q:ℝ)∈scCountableLpGroup hb:=by
  change _∈range (scRationalListSum hb)
  exact ⟨[(t,q)],by simp [scRationalListSum,scRationalTerm]⟩

theorem sc_real_basis_indicator_mem_closure {b:Set (Set X)}(hb:IsTopologicalBasis b)(t:scFiniteBasisUnion b)(c:ℝ):
    scBasisIndicator hb t c∈(scCountableLpGroup hb).topologicalClosure:=by
  refine DenseRange.induction_on (p:=fun q:ℝ=>scBasisIndicator hb t q∈(scCountableLpGroup hb).topologicalClosure) (Rat.denseRange_cast (𝕜:=ℝ)) c ?_ ?_
  · exact (scCountableLpGroup hb).isClosed_topologicalClosure.preimage (sc_basis_indicator_continuous hb t)
  · intro q
    exact (scCountableLpGroup hb).le_topologicalClosure (sc_rational_basis_indicator_mem hb t q)

theorem sc_all_indicator_mem_closure {b:Set (Set X)}(hb:IsTopologicalBasis b)
    (A:Set X)(hA:MeasurableSet A)(hfin:volume A≠⊤)(c:ℝ):
    (indicatorConstLp (ENNReal.ofReal (5/2:ℝ)) hA hfin c:ScottDualLp)∈(scCountableLpGroup hb).topologicalClosure:=by
  obtain ⟨t,ht⟩:=sc_indicator_basis_tendsto hb A hA hfin c
  exact (scCountableLpGroup hb).isClosed_topologicalClosure.mem_of_tendsto ht
    (Eventually.of_forall (fun n=>sc_real_basis_indicator_mem_closure hb (t n) c))

/-- Actual L^(5/2)(R³) has an actual countable dense family of tests.
The final closure uses pinned Lp induction and finite-measure regularity,
not an imported separability or reflexivity statement. -/
theorem sc_dualLp_countable_dense_tests :
    ∃ e:ℕ→ScottDualLp,DenseRange e:=by
  obtain ⟨b,hc,_,hb⟩:=exists_countable_basis X
  let G:=(scCountableLpGroup hb)
  have hg:∀ v:ScottDualLp,v∈G.topologicalClosure:=by
    intro v
    apply Lp.induction (by simp:ENNReal.ofReal (5/2:ℝ)≠⊤)
      (motive:=fun v=>v∈G.topologicalClosure)
    · intro c s hs hμs
      rw [Lp.simpleFunc.coe_indicatorConst]
      exact sc_all_indicator_mem_closure hb s hs hμs.ne c
    · intro f g hf hg _ h1 h2
      exact G.topologicalClosure.add_mem h1 h2
    · exact G.isClosed_topologicalClosure
  obtain ⟨e,he⟩:∃ e:ℕ→ScottDualLp,(↑G:Set ScottDualLp)=range e:=
    (sc_countable_lp_group_countable hc hb).exists_eq_range ⟨0,G.zero_mem⟩
  refine ⟨e,?_⟩
  change Dense (range e)
  rw [←he]
  intro v
  rw [←AddSubgroup.topologicalClosure_coe]
  exact hg v

end
end ScottKinetic
#print axioms ScottKinetic.sc_dualLp_countable_dense_tests
