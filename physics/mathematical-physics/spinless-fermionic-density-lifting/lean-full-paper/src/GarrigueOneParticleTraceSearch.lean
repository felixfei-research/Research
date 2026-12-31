import GarrigueOneParticleOperator
import GarrigueOneParticleDensityChart
import GarrigueMixedOperatorTraceSearch
set_option maxHeartbeats 2000000
noncomputable section
open scoped ENNReal Topology BigOperators
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {d:ℕ} {κ:Type*} [Countable κ] [DecidableEq κ] [Nonempty κ]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin 1→E)
local notation "P" => PhysicalPoint d
local notation "Y" => PhysicalConfig d 0
local notation "R" => ActualNonnegativeH1Root d
local notation "V" => (complexFermionGraph (N:=0) (d:=d))
local notation "K" => lp (fun _:κ=>ℂ) 2
local notation "L" => Lp ℂ 2 (volume:Measure Y)
local instance : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K

abbrev normalizedOneParticleRoot {Ω:Set E} := {r:R Ω // (∫ x:X,r.val.1 x^2)=1}

def oneParticlePhysicalTraceSearch {Ω:Set E} (b:HilbertBasis κ ℂ L) (r:normalizedOneParticleRoot (Ω:=Ω)) : Set ℝ :=
  {e|∃ Γ:L→L[ℂ] L,Γ.IsPositive ∧ positiveTrace b Γ=1 ∧
    ∃ p:lp (fun _:κ=>V (actualPhysicalProductDomain 0 Ω)) 2,
      Γ=ensembleOperator (physicalGraphColumns (N:=0) (d:=d) p) ∧
      physicalColumnDensity (N:=0) (d:=d) p=ᵐ[volume] (fun x:P=>singletonRootEuclidean r.val x^2) ∧
      e=∑' j,physicalKinetic (N:=0) (d:=d) (p j)}

theorem oneParticleColumn_mass {Ω:Set E} (r:normalizedOneParticleRoot (Ω:=Ω))
    (p:lp (fun _:κ=>V (actualPhysicalProductDomain 0 Ω)) 2)
    (hAmp:∀ᵐ x:X ∂volume,r.val.val.1 x=‖(purifiedGraph (N:=0) (d:=d) p).1 x‖) :
    ‖physicalGraphColumns (N:=0) (d:=d) p‖^2=1 := by
  rw [←purifiedGraph_mass p,←r.property]
  exact integral_congr_ae (hAmp.mono fun x hx=>congrArg (fun t:ℝ=>t^2) hx.symm)

theorem oneParticleTraceSearch_eq {Ω:Set E} (b:HilbertBasis κ ℂ L) (r:normalizedOneParticleRoot (Ω:=Ω)) :
    oneParticlePhysicalTraceSearch b r=oneParticleColumnSearchValues (κ:=κ) r.val := by
  ext e
  constructor
  · rintro ⟨Γ,hΓ,hTr,p,hΓp,hρ,hE⟩
    exact ⟨p,(oneParticleColumn_density_equiv r.val p).mp hρ,hE⟩
  · rintro ⟨p,hAmp,hE⟩
    let a:=physicalGraphColumns (N:=0) (d:=d) p
    have hm:‖a‖^2=1:=oneParticleColumn_mass r p hAmp
    have hTr:positiveTrace b (ensembleOperator a)=1:=by
      rw [ensembleOperator_trace b a (hilbertColumn_summable a),←hilbertColumn_norm_sq,hm]
      simp
    exact ⟨ensembleOperator a,ensembleOperator_positive a (hilbertColumn_summable a),hTr,p,rfl,
      (oneParticleColumn_density_equiv r.val p).mpr hAmp,hE⟩

theorem oneParticlePhysicalTrace_exact {Ω:Set E} (hΩ:IsOpen Ω) (b:HilbertBasis κ ℂ L)
    (r:normalizedOneParticleRoot (Ω:=Ω)) :
    IsLeast (oneParticlePhysicalTraceSearch b r) (rootWeizsaecker r.val) := by
  rw [oneParticleTraceSearch_eq]
  exact oneParticleColumn_search_eq hΩ r.val

theorem oneParticlePhysicalTrace_continuous {Ω:Set E} (hΩ:IsOpen Ω) (b:HilbertBasis κ ℂ L) :
    Continuous (fun r:normalizedOneParticleRoot (Ω:=Ω)=>sInf (oneParticlePhysicalTraceSearch b r)) := by
  have h:(fun r:normalizedOneParticleRoot (Ω:=Ω)=>sInf (oneParticlePhysicalTraceSearch b r))=fun r=>rootWeizsaecker r.val :=
    funext fun r=>(oneParticlePhysicalTrace_exact hΩ b r).csInf_eq
  rw [h]
  exact rootWeizsaecker_continuous.comp continuous_subtype_val

#print axioms oneParticleTraceSearch_eq
#print axioms oneParticlePhysicalTrace_exact
#print axioms oneParticlePhysicalTrace_continuous
end GarrigueFull
