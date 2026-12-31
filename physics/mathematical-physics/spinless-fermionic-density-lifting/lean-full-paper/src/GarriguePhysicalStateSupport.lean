import GarrigueActualH1Support
import GarriguePhysicalPureCompact

set_option maxHeartbeats 1400000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ}
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "Y" => PhysicalConfig d N
local notation "L" => Lp ℂ 2 (volume:Measure Y)
local notation "V" => (complexFermionGraph (N:=N) (d:=d))

def euclideanPhysicalDomain (Ω:Set X) : Set Y :=
  physicalEuclideanCLE.symm ⁻¹' Ω

theorem euclideanFermion_zero_on_complement {Ω:Set X} (hΩ:MeasurableSet Ω) (z:V Ω) :
    ∀ᵐ y ∂(volume:Measure Y).restrict (euclideanPhysicalDomain Ω)ᶜ,euclideanFermionValueCLM Ω z y=0 := by
  let f:=complexFermionValueMap Ω z
  have hF:=actualH1_zero_on_complement hΩ (complexFermionClass z) (complexFermionClass_H1 z)
  change ∀ᵐ x ∂(volume:Measure X).restrict Ωᶜ,f x=0 at hF
  have hFa:∀ᵐ x:X ∂volume,x∉Ω→f x=0 := (ae_restrict_iff' hΩ.compl).mp hF
  have hE:∀ᵐ y:Y ∂volume,physicalEuclideanCLE.symm y∉Ω→f (physicalEuclideanCLE.symm y)=0 :=
    (physicalEuclideanCLE_symm_preserving (N:=N) (d:=d)).quasiMeasurePreserving.ae hFa
  have hC:(euclideanFermionValueCLM Ω z:Y→ℂ)=ᵐ[volume] fun y=>f (physicalEuclideanCLE.symm y) :=
    Lp.coeFn_compMeasurePreserving f physicalEuclideanCLE_symm_preserving
  apply (ae_restrict_iff' (hΩ.preimage physicalEuclideanCLE.symm.continuous.measurable).compl).mpr
  filter_upwards [hE,hC] with y hy hc hyDom
  exact hc.trans (hy hyDom)

theorem euclideanFermionCLM_alternating {Ω:Set X} (z:V Ω) :
    complexSpinlessAntisymmetric (euclideanFermionValueCLM Ω z) := by
  intro σ
  have h:=euclideanFermion_antisymmetric z σ
  have he:(euclideanFermionValueCLM Ω z:Y→ℂ)=ᵐ[volume] euclideanFermionValue z := by
    rw [euclideanFermionValueCLM_eq]
    exact (euclideanFermionValue_memLp z).coeFn_toLp
  filter_upwards [h,he,(euclidean_value_perm_preserving (d:=d) σ).quasiMeasurePreserving.ae he] with y hy h1 h2
  rw [h2,h1,hy]

#print axioms euclideanFermion_zero_on_complement
#print axioms euclideanFermionCLM_alternating
end GarrigueFull
