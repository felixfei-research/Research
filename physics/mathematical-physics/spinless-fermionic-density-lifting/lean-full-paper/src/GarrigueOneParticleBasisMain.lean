import GarrigueOneParticleTraceSearch
import GarrigueOriginalBasisExistence
import GarrigueOneParticlePureNormalized
set_option maxHeartbeats 1500000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "L" => Lp ℂ 2 (volume:Measure (PhysicalConfig d 0))

theorem oneParticle_basis_exists {Ω:Set E} (hΩ:IsOpen Ω) (r:normalizedOneParticleRoot (d:=d) (Ω:=Ω)) :
    ∃ s:Set L,∃ b:HilbertBasis s ℂ L,Countable s ∧ Nonempty s := by
  obtain ⟨s,b,hc⟩:=physical_euclidean_L2_countableBasis 0 d
  have hE:= (oneParticleColumn_search_eq (κ:=Unit) hΩ r.val).1
  obtain ⟨p,hAmp,hEnergy⟩:=hE
  let a:=physicalGraphColumns (N:=0) (d:=d) p
  have hm:‖a‖^2=1:=oneParticleColumn_mass r p hAmp
  have hx:a ()≠0:=by
    intro h
    have hz:a=0:=by apply lp.ext; funext j; cases j; exact h
    rw [hz,norm_zero] at hm
    norm_num at hm
  exact ⟨s,b,hc,basis_nonempty_of_nonzero b (a ()) hx⟩

theorem original_garrigue_oneParticle_both {Ω:Set E} (hΩ:IsOpen Ω) (r₀:normalizedOneParticleRoot (d:=d) (Ω:=Ω)) :
    Continuous (fun r:normalizedOneParticleRoot (d:=d) (Ω:=Ω)=>sInf (oneParticlePureNormalizedSearch r.val)) ∧
    ∃ s:Set L,∃ b:HilbertBasis s ℂ L,Countable s ∧ Nonempty s ∧
      Continuous (fun r:normalizedOneParticleRoot (d:=d) (Ω:=Ω)=>sInf (oneParticlePhysicalTraceSearch b r)) := by
  refine ⟨original_garrigue_oneParticle_pure_continuity hΩ,?_⟩
  obtain ⟨s,b,hc,hn⟩:=oneParticle_basis_exists hΩ r₀
  letI : Countable s:=hc
  letI : Nonempty s:=hn
  classical
  exact ⟨s,b,hc,hn,oneParticlePhysicalTrace_continuous hΩ b⟩

#print axioms oneParticle_basis_exists
#print axioms original_garrigue_oneParticle_both
end GarrigueFull
