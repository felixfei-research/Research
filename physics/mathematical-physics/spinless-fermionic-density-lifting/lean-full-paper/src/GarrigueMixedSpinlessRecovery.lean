import GarrigueExtractSpinlessState
import GarriguePurifiedGraphStrong
import GarrigueOriginalLiftingOpen

set_option maxHeartbeats 1300000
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

local instance : Nontrivial K := by
  let i:κ:=Classical.choice inferInstance
  refine ⟨⟨lp.single 2 i (1:ℂ),0,?_⟩⟩
  intro h
  have he:=congrArg (fun x:K=>x i) h
  simpa using he

theorem mixed_spinless_recovery {Ω:Set E} (hΩ:IsOpen Ω)
    (r:ℕ→R Ω) (r₀:R Ω) (hr:Tendsto (fun n=>(r n).val) atTop (𝓝 r₀.val))
    (p:lp (fun _:κ=>V (actualPhysicalProductDomain (m+1) Ω)) 2)
    (hm:‖physicalGraphColumns (N:=m+1) (d:=d) p‖^2=1)
    (hρ:physicalColumnDensity (N:=m+1) (d:=d) p=ᵐ[volume] fun x:P=>euclideanDensityRoot r₀ x^2) :
    ∃ t:ℕ→ActualSpinlessState m d K Ω,
      (∀ n,spinlessDensityMap hΩ (t n)=r n) ∧
      Tendsto (fun n=>(t n).val) atTop (𝓝 ((purifiedSpinlessState p hm).val)) := by
  let s:=purifiedSpinlessState p hm
  have hs:spinlessDensityMap hΩ s=r₀:=purifiedSpinless_density_eq hΩ p hm r₀ hρ
  obtain ⟨u,hu⟩:=exists_norm_eq K (by norm_num:0≤(1:ℝ))
  have hr':Tendsto (fun n=>(r n).val) atTop (𝓝 (spinlessDensityMap hΩ s).val):=hs.symm ▸ hr
  exact original_strong_spinless_lifting hΩ u hu s r hr'

#print axioms mixed_spinless_recovery
end GarrigueFull
