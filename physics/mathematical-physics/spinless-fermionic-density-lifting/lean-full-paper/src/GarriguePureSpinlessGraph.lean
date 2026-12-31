import GarriguePhysicalPureCompact
import GarrigueDensityCartesianChart

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {m d:ℕ}
local notation "N" => (m+1)
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => PhysicalConfig d N
local notation "Z" => ActualH1Ambient N d ℂ
local notation "S" => ActualSpinlessState m d ℂ

def pureGraphOfState {Ω:Set E} (s:S Ω) : complexFermionGraph («N»:=N) (d:=d) (actualPhysicalProductDomain N Ω) := by
  let v:complexH1HilbertSubspace («N»:=N) (d:=d) (actualPhysicalProductDomain N Ω) :=
    ⟨complexGraphHilbertEquiv.symm s.val,by
      change complexGraphHilbertEquiv (complexGraphHilbertEquiv.symm s.val)∈actualH1ZeroSet (actualPhysicalProductDomain N Ω)
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact s.property.1⟩
  refine ⟨v,?_⟩
  change complexAlternatingClass (complexH1ValueMap _ v)
  have he:complexH1ValueMap _ v=s.val.1 := by
    change (complexGraphHilbertEquiv (complexGraphHilbertEquiv.symm s.val)).1=_
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [he]
  exact s.property.2.2

theorem pureGraphOfState_class {Ω:Set E} (s:S Ω) : complexFermionClass (pureGraphOfState s)=s.val :=
  complexGraphHilbertEquiv.apply_symm_apply _

theorem pureGraphOfState_mass {Ω:Set E} (s:S Ω) : ‖euclideanFermionValueCLM («N»:=N) (d:=d) (actualPhysicalProductDomain N Ω) (pureGraphOfState s)‖^2=1 := by
  rw [euclideanFermionValueCLM_norm,←Lp_square_integral_real]
  change (∫ x,‖(complexFermionClass (pureGraphOfState s)).1 x‖^2)=1
  rw [pureGraphOfState_class]
  exact s.property.2.1

def pureStateOfGraph {Ω:Set E}
    (p:complexFermionGraph («N»:=N) (d:=d) (actualPhysicalProductDomain N Ω))
    (hm:‖euclideanFermionValueCLM («N»:=N) (d:=d) (actualPhysicalProductDomain N Ω) p‖^2=1) : S Ω := by
  refine ⟨complexFermionClass p,complexFermionClass_H1 p,?_,complexFermionValueMap_alternating p⟩
  change (∫ x,‖complexFermionValueMap («N»:=N) (d:=d) (actualPhysicalProductDomain N Ω) p x‖^2)=1
  rw [Lp_square_integral_real,←euclideanFermionValueCLM_norm]
  exact hm

theorem pureGraphOfState_inverse {Ω:Set E}
    (p:complexFermionGraph («N»:=N) (d:=d) (actualPhysicalProductDomain N Ω))
    (hm:‖euclideanFermionValueCLM («N»:=N) (d:=d) (actualPhysicalProductDomain N Ω) p‖^2=1) : pureGraphOfState (pureStateOfGraph p hm)=p := by
  apply complexFermionValueMap_injective
  change (complexFermionClass (pureGraphOfState (pureStateOfGraph p hm))).1=(complexFermionClass p).1
  rw [pureGraphOfState_class]
  rfl

theorem pureGraphOfState_continuous {Ω:Set E} : Continuous (pureGraphOfState (m:=m) (d:=d) (Ω:=Ω)) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact complexGraphHilbertEquiv.symm.continuous.comp continuous_subtype_val

#print axioms pureGraphOfState_class
#print axioms pureGraphOfState_mass
#print axioms pureGraphOfState_inverse
#print axioms pureGraphOfState_continuous
end GarrigueFull
