import GarrigueOneParticleSearch
set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal Topology BigOperators
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin 1→E)
local notation "I" => (Fin 1×Fin (d+1))
local notation "R" => ActualNonnegativeH1Root d

def oneParticlePureNormalizedSearch {Ω:Set E} (r:R Ω) : Set ℝ :=
  {e|∃ z:ActualH1Ambient 0 d ℂ,z∈actualH1ZeroSet (actualPhysicalProductDomain 0 Ω) ∧
    (∫ x:X,‖z.1 x‖^2)=1 ∧ (∀ᵐ x:X ∂volume,r.val.1 x=‖z.1 x‖) ∧ e=∑ i:I,‖z.2 i‖^2}

theorem oneParticlePureNormalized_eq {Ω:Set E} (r:R Ω) (hr:(∫ x:X,r.val.1 x^2)=1) :
    oneParticlePureNormalizedSearch r=oneParticleSearchValues (H:=ℂ) r := by
  ext e
  constructor
  · rintro ⟨z,hz,hm,ha,he⟩
    exact ⟨z,hz,ha,he⟩
  · rintro ⟨z,hz,ha,he⟩
    refine ⟨z,hz,?_,ha,he⟩
    rw [←hr]
    exact integral_congr_ae (ha.mono fun x hx=>congrArg (fun t:ℝ=>t^2) hx.symm)

theorem oneParticlePureNormalized_exact {Ω:Set E} (hΩ:IsOpen Ω) (r:R Ω) (hr:(∫ x:X,r.val.1 x^2)=1) :
    IsLeast (oneParticlePureNormalizedSearch r) (rootWeizsaecker r) := by
  rw [oneParticlePureNormalized_eq r hr]
  exact oneParticleSearchValues_exact (H:=ℂ) hΩ r

theorem original_garrigue_oneParticle_pure_continuity {Ω:Set E} (hΩ:IsOpen Ω) :
    Continuous (fun r:{r:R Ω//(∫ x:X,r.val.1 x^2)=1}=>sInf (oneParticlePureNormalizedSearch r.val)) := by
  have h:(fun r:{r:R Ω//(∫ x:X,r.val.1 x^2)=1}=>sInf (oneParticlePureNormalizedSearch r.val))=
      fun r=>rootWeizsaecker r.val := funext fun r=>(oneParticlePureNormalized_exact hΩ r.val r.property).csInf_eq
  rw [h]
  exact rootWeizsaecker_continuous.comp continuous_subtype_val

#print axioms oneParticlePureNormalized_exact
#print axioms original_garrigue_oneParticle_pure_continuity
end GarrigueFull
