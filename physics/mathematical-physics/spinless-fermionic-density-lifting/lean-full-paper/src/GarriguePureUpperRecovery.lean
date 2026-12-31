import GarriguePureStateDensity
import GarrigueOriginalLiftingOpen

set_option maxHeartbeats 1300000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {m d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "P" => PhysicalPoint d
local notation "V" => (complexFermionGraph (N:=m+1) (d:=d))
local notation "R" => ActualDensityState m d

theorem pure_upper_recovery {Ω:Set E} (hΩ:IsOpen Ω)
    (r:ℕ→R Ω) (r₀:R Ω) (hr:Tendsto (fun n=>(r n).val) atTop (𝓝 r₀.val))
    (p:V (actualPhysicalProductDomain (m+1) Ω))
    (hm:‖euclideanFermionValueCLM (N:=m+1) (d:=d) (actualPhysicalProductDomain (m+1) Ω) p‖^2=1)
    (hρ:pureGraphDensity (N:=m+1) (d:=d) p=ᵐ[volume] fun x:P=>euclideanDensityRoot r₀ x^2) :
    ∃ q:ℕ→V (actualPhysicalProductDomain (m+1) Ω),
      (∀ n,‖euclideanFermionValueCLM (N:=m+1) (d:=d) (actualPhysicalProductDomain (m+1) Ω) (q n)‖^2=1) ∧
      (∀ n,pureGraphDensity (N:=m+1) (d:=d) (q n)=ᵐ[volume] fun x:P=>euclideanDensityRoot (r n) x^2) ∧
      Tendsto q atTop (𝓝 p) := by
  let s:=pureStateOfGraph p hm
  have hs:spinlessDensityMap hΩ s=r₀:=pureState_density_eq hΩ s r₀ (by rw [pureGraphOfState_inverse];exact hρ)
  have hr':Tendsto (fun n=>(r n).val) atTop (𝓝 (spinlessDensityMap hΩ s).val):=hs.symm ▸ hr
  obtain ⟨t,ht,hT⟩:=original_strong_spinless_lifting hΩ (1:ℂ) (by simp) s r hr'
  let q n:=pureGraphOfState (t n)
  refine ⟨q,fun n=>pureGraphOfState_mass (t n),?_,?_⟩
  · intro n
    have h:=pureState_density_chart hΩ (t n)
    rwa [ht n] at h
  · have ht':Tendsto t atTop (𝓝 s):=tendsto_subtype_rng.mpr hT
    have h:=pureGraphOfState_continuous.continuousAt.tendsto.comp ht'
    rw [show pureGraphOfState s=p from pureGraphOfState_inverse p hm] at h
    exact h

#print axioms pure_upper_recovery
end GarrigueFull
