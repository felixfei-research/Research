import ScottActualTagContinuousRep

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)
set_option maxHeartbeats 1200000

def actualIonicTagDom (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(t:Fin s)(u:(A).domain):
    (actualFreeKinetic (H:=fermionicSector (s:=s) idx) (d:=3)).domain:=
  Classical.choose ((actualFreeKinetic (H:=fermionicSector (s:=s) idx) (d:=3)).mem_graph_iff.mp
    (curried_ionic_tag_kinetic_graph e idx t u))

theorem actual_ionic_tag_dom_value (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(t:Fin s)(u:(A).domain):
    ((actualIonicTagDom e idx t u):Lp (fermionicSector (s:=s) idx) 2 (volume:Measure (Space 3)))=
      curriedIonicFieldMap e idx t (u:L):=
  (Classical.choose_spec ((actualFreeKinetic (H:=fermionicSector (s:=s) idx) (d:=3)).mem_graph_iff.mp
    (curried_ionic_tag_kinetic_graph e idx t u))).1

/-- Canonical continuous spin-summed density for an actual full
physical H² state in the fermionic sector. -/
def physicalContinuousDensity (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(u:(A).domain)(x:Space 3):ℝ:=
  (n+1:ℝ)*∑ t:Fin s,‖actualTagContinuousRep (actualIonicTagDom e idx t u) x‖^2

theorem physical_continuous_density_cont (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(u:(A).domain):
    Continuous (physicalContinuousDensity e idx u):=by
  unfold physicalContinuousDensity
  apply Continuous.mul continuous_const
  apply continuous_finset_sum
  intro t _
  exact (actual_tag_continuous_rep (actualIonicTagDom e idx t u)).1.norm.pow 2

theorem physical_continuous_density_ae (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(u:(A).domain)(hu:(u:L)∈fermionicSector (tagProductIndex e idx)):
    physicalTaggedDensity e (u:L)=ᵐ[volume] physicalContinuousDensity e idx u:=by
  have ht:∀ᵐ x ∂(volume:Measure (Space 3)),∀ t:Fin s,
      curriedIonicFieldMap e idx t (u:L) x=actualTagContinuousRep (actualIonicTagDom e idx t u) x:=by
    rw [Filter.eventually_all]
    intro t
    have h:=(actual_tag_continuous_rep (actualIonicTagDom e idx t u)).2
    rw [actual_ionic_tag_dom_value e idx t u] at h
    exact h
  filter_upwards [actual_tag_density_spin_sum e idx (u:L) hu,ht] with x hx ht
  rw [hx]
  unfold physicalContinuousDensity
  simp_rw [ht]

end
end ScottKinetic
#print axioms ScottKinetic.physical_continuous_density_cont
#print axioms ScottKinetic.physical_continuous_density_ae
