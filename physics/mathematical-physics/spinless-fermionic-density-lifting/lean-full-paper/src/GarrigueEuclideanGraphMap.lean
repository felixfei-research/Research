import GarrigueComplexCellProjection
import GarrigueComplexGraphKinetic

set_option maxHeartbeats 1500000
noncomputable section
open scoped ENNReal BigOperators
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ}
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "Y" => PhysicalConfig d N
local notation "I" => PhysicalAxis d N
local notation "L" => Lp ℂ 2 (volume:Measure Y)
local notation "V" => complexFermionGraph

def euclideanFermionValue {Ω:Set X} (z:V Ω) : Y→ℂ :=
  fun y=>complexFermionValueMap Ω z (physicalEuclideanCLE.symm y)

def euclideanFermionJet {Ω:Set X} (z:V Ω) (i:I) : Y→ℂ :=
  fun y=>complexFermionJetMap Ω i z (physicalEuclideanCLE.symm y)

theorem euclideanFermionValue_memLp {Ω:Set X} (z:V Ω) : MemLp (euclideanFermionValue z) 2 volume :=
  (Lp.memLp (complexFermionValueMap Ω z)).comp_measurePreserving physicalEuclideanCLE_symm_preserving

theorem euclideanFermionJet_memLp {Ω:Set X} (z:V Ω) (i:I) : MemLp (euclideanFermionJet z i) 2 volume :=
  (Lp.memLp (complexFermionJetMap Ω i z)).comp_measurePreserving physicalEuclideanCLE_symm_preserving

def euclideanLpIso : Lp ℂ 2 (volume:Measure X)→ₗᵢ[ℂ] L :=
  Lp.compMeasurePreservingₗᵢ ℂ physicalEuclideanCLE.symm physicalEuclideanCLE_symm_preserving

def euclideanFermionValueCLM (Ω:Set X) : V Ω→L[ℂ] L :=
  euclideanLpIso.toContinuousLinearMap.comp
    (complexFermionValueMap Ω)

theorem euclideanFermionValueCLM_injective (Ω:Set X) :
    Function.Injective (euclideanFermionValueCLM Ω) :=
  (euclideanLpIso (N:=N) (d:=d)).injective.comp
    (complexFermionValueMap_injective Ω)

theorem euclideanFermionValueCLM_eq {Ω:Set X} (z:V Ω) :
    euclideanFermionValueCLM Ω z=(euclideanFermionValue_memLp z).toLp (euclideanFermionValue z) := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving (complexFermionValueMap Ω z) physicalEuclideanCLE_symm_preserving).trans
    (euclideanFermionValue_memLp z).coeFn_toLp.symm

theorem euclideanFermionValueCLM_norm {Ω:Set X} (z:V Ω) :
    ‖euclideanFermionValueCLM Ω z‖=‖complexFermionValueMap Ω z‖ :=
  (euclideanLpIso (N:=N) (d:=d)).norm_map (complexFermionValueMap Ω z)

theorem euclideanFermionJet_integral {Ω:Set X} (z:V Ω) (i:I) :
    (∫ y,‖euclideanFermionJet z i y‖^2)=‖complexFermionJetMap Ω i z‖^2 := by
  rw [actual_complex_L2_norm_square_integral (N:=N) (d:=d) (K:=ℂ)]
  exact physicalEuclideanCLE_symm_preserving.integral_comp physicalEuclideanCLE.symm.toHomeomorph.measurableEmbedding
    (fun x:X=>‖complexFermionJetMap Ω i z x‖^2)

theorem physical_fermion_complex_weak {Ω:Set X} (z:V Ω) (i:I) :
    complexPhysicalWeakDerivative i (euclideanFermionValue z) (euclideanFermionJet z i) :=
  physical_graph_weak_complex (complexFermionClass_H1 z) i

#print axioms euclideanFermionValueCLM_injective
#print axioms euclideanFermionValueCLM_eq
#print axioms euclideanFermionValueCLM_norm
#print axioms euclideanFermionJet_integral
#print axioms physical_fermion_complex_weak
end GarrigueFull
