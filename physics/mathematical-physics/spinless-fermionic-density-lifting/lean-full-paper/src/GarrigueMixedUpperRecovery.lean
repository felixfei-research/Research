import GarrigueMixedSpinlessRecovery
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {m d:ℕ} {κ:Type*} [Countable κ] [DecidableEq κ] [Nonempty κ]
local notation "E" => (Fin (d+1)→ℝ)
local notation "P" => PhysicalPoint d
local notation "V" => (complexFermionGraph (N:=m+1) (d:=d))
local notation "K" => lp (fun _:κ=>ℂ) 2
local notation "R" => ActualDensityState m d
local instance : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K

theorem mixed_upper_recovery {Ω:Set E} (hΩ:IsOpen Ω)
    (r:ℕ→R Ω) (r₀:R Ω) (hr:Tendsto (fun n=>(r n).val) atTop (𝓝 r₀.val))
    (p:lp (fun _:κ=>V (actualPhysicalProductDomain (m+1) Ω)) 2)
    (hm:‖physicalGraphColumns (N:=m+1) (d:=d) p‖^2=1)
    (hρ:physicalColumnDensity (N:=m+1) (d:=d) p=ᵐ[volume] fun x:P=>euclideanDensityRoot r₀ x^2) :
    ∃ q:ℕ→lp (fun _:κ=>V (actualPhysicalProductDomain (m+1) Ω)) 2,
      (∀ n,‖physicalGraphColumns (N:=m+1) (d:=d) (q n)‖^2=1) ∧
      (∀ n,physicalColumnDensity (N:=m+1) (d:=d) (q n)=ᵐ[volume] fun x:P=>euclideanDensityRoot (r n) x^2) ∧
      Tendsto q atTop (𝓝 p) := by
  have H : ∃ t:ℕ→ActualSpinlessState m d K Ω, (∀ n,spinlessDensityMap hΩ (t n)=r n) ∧ Tendsto (fun n=>(t n).val) atTop (𝓝 ((purifiedSpinlessState p hm).val)) := mixed_spinless_recovery (m:=m) (d:=d) (κ:=κ) (Ω:=Ω) hΩ r r₀ hr p hm hρ
  rcases H with ⟨t,ht,hT⟩
  let q n:=spinlessExtractColumns (t n)
  refine ⟨q,fun n=>spinlessExtractColumns_mass (t n),?_,?_⟩
  · intro n
    have h:=purifiedSpinless_density_chart hΩ (q n) (spinlessExtractColumns_mass (t n))
    rw [show purifiedSpinlessState (q n) (spinlessExtractColumns_mass (t n))=t n from purifiedState_extractSpinless (t n),ht n] at h
    exact h
  · apply purifiedGraph_strong_inverse (N:=m+1) (d:=d) (κ:=κ)
    simpa only [q,spinlessExtractColumns_purified] using hT

#print axioms mixed_upper_recovery
end GarrigueFull
