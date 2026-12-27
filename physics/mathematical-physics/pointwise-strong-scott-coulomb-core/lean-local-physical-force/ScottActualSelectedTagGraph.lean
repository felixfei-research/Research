import ScottIonicCurryEmbed

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "L'" => Lp (SpinSpace n s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "F" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)
local notation "A'" => actualFreeKinetic (H:=SpinSpace n s) (d:=(k+3)+3)
local notation "B'" => actualFreeKinetic (H:=F) (d:=3)
set_option maxHeartbeats 1000000

/-- The actual spin-selected physical full L² vector lies in the
genuine full free H² domain. Its curried tag value is the embedding
of the actual ionic state, not only a formal representative. -/
theorem actual_spin_selected_full_graph (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(t:Fin s)(u:(A).domain)
    (hu:(u:L)∈fermionicSector (tagProductIndex e idx)):
    let P:=(spinTagSelect (n:=n) t).compLpL 2 (volume:Measure (Space ((k+3)+3)))
    let I:=(ionicInclusion (s:=s) idx).compLpL 2 (volume:Measure (Space 3))
    ∃ q:(A').domain,(q:L')=P (u:L) ∧
      physicalTaggedCurry (H:=SpinSpace n s) e (q:L')=I (curriedIonicFieldMap e idx t (u:L)):=by
  intro P I
  let q:(A').domain:=⟨P (u:L),coefficient_free_domain (spinTagSelect t) u⟩
  refine ⟨q,rfl,?_⟩
  exact (physical_ionic_embed_curry e idx t (u:L) hu).symm

end
end ScottKinetic
#print axioms ScottKinetic.actual_spin_selected_full_graph
