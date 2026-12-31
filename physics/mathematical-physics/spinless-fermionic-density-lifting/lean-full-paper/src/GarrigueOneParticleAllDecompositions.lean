import GarrigueOneParticleTraceSearch
import GarriguePhysicalTraceReindex
import GarrigueFiniteKineticOperator
set_option maxHeartbeats 1800000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {d:ℕ} {ι κ:Type*} [Countable ι] [Countable κ] [DecidableEq κ]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin 1→E)
local notation "P" => PhysicalPoint d
local notation "V" => (complexFermionGraph (N:=0) (d:=d))
local notation "L" => Lp ℂ 2 (volume:Measure (PhysicalConfig d 0))

theorem oneParticleTrace_all_decompositions {Ω:Set E}
    (b:HilbertBasis κ ℂ L) (r:normalizedOneParticleRoot (d:=d) (Ω:=Ω))
    (p:lp (fun _:ι=>V (actualPhysicalProductDomain 0 Ω)) 2)
    (hm:‖physicalGraphColumns (N:=0) (d:=d) p‖^2=1)
    (hρ:physicalColumnDensity (N:=0) (d:=d) p=ᵐ[volume] fun x:P=>singletonRootEuclidean r.val x^2) :
    (∑' j,physicalKinetic (N:=0) (d:=d) (p j))∈oneParticlePhysicalTraceSearch b r := by
  classical
  have hRe : ∃ q:lp (fun _:κ=>V (actualPhysicalProductDomain 0 Ω)) 2,
      ensembleOperator q=ensembleOperator p ∧
      ensembleOperator (physicalGraphColumns (N:=0) (d:=d) q)=ensembleOperator (physicalGraphColumns (N:=0) (d:=d) p) :=
    physicalMixedTrace_reindex b p hm
  obtain ⟨q,hCov,hPhys⟩:=hRe
  let a:=physicalGraphColumns (N:=0) (d:=d) p
  have hTr:positiveTrace b (ensembleOperator a)=1:=by
    rw [ensembleOperator_trace b a (hilbertColumn_summable a),←hilbertColumn_norm_sq,show ‖a‖^2=1 from hm]
    simp
  have hρq:=(physicalGraphColumns_covariance_density q p hPhys).trans hρ
  let F:=complexFermionJetMap (N:=0) (d:=d) (actualPhysicalProductDomain 0 Ω)
  have hE:(∑' j,physicalKinetic (N:=0) (d:=d) (p j))=∑' j,physicalKinetic (N:=0) (d:=d) (q j) := by
    change (∑' j,∑ i,‖F i (p j)‖^2)=∑' j,∑ i,‖F i (q j)‖^2
    rw [columnProbeEnergy_tsum F p,columnProbeEnergy_tsum F q]
    exact columnProbeEnergy_covariance F p q hCov.symm
  exact ⟨ensembleOperator a,ensembleOperator_positive a (hilbertColumn_summable a),hTr,q,hPhys.symm,hρq,hE⟩

#print axioms oneParticleTrace_all_decompositions
end GarrigueFull
