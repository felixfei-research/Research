import GarrigueExtractSpinlessState
import GarrigueActualMixedEnergy
import GarrigueOriginalLiftingOpen

set_option maxHeartbeats 1500000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {m d:ℕ} {κ:Type*} [Countable κ] [DecidableEq κ] [Nonempty κ]
local notation "E" => (Fin (d+1)→ℝ)
local notation "P" => PhysicalPoint d
local notation "V" => (complexFermionGraph (N:=m+1) (d:=d))
local notation "R" => ActualDensityState m d
local notation "K" => lp (fun _:κ=>ℂ) 2
local instance : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K

local instance : Nontrivial K := by
  let i:κ:=Classical.choice inferInstance
  refine ⟨⟨lp.single 2 i (1:ℂ),0,?_⟩⟩
  intro h
  have he:=congrArg (fun x:K=>x i) h
  simpa using he

def mixedSearchValues {Ω:Set E} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (r:R Ω) : Set ℝ :=
  {e|∃ p:lp (fun _:κ=>V (actualPhysicalProductDomain (m+1) Ω)) 2,
    ‖physicalGraphColumns (N:=m+1) (d:=d) p‖^2=1 ∧
    physicalColumnDensity (N:=m+1) (d:=d) p=ᵐ[volume] (fun x:P=>euclideanDensityRoot r x^2) ∧
    e=actualMixedEnergy (N:=m+1) (d:=d) hw hf hC h p}

theorem mixedSearchValues_nonempty {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty) {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (r:R Ω) :
    (mixedSearchValues (κ:=κ) hw hf hC h r).Nonempty := by
  obtain ⟨u,hu⟩:=exists_norm_eq K (by norm_num:0≤(1:ℝ))
  obtain ⟨s,hs⟩:=original_spinless_density_surjective hΩ hne u hu r
  let p:=spinlessExtractColumns s
  have hm:=spinlessExtractColumns_mass s
  have hρ:=purifiedSpinless_density_chart hΩ p hm
  rw [show purifiedSpinlessState p hm=s from purifiedState_extractSpinless s,hs] at hρ
  exact ⟨actualMixedEnergy hw hf hC h p,p,hm,hρ,rfl⟩

theorem mixedSearchValues_nonneg {Ω:Set E} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (r:R Ω) :
    ∀ e∈mixedSearchValues (κ:=κ) hw hf hC h r,0≤e := by
  rintro e ⟨p,hm,hρ,rfl⟩
  exact columnProbeEnergy_nonneg (actualEnergyProbes (N:=m+1) (d:=d) (Ω:=actualPhysicalProductDomain (m+1) Ω) hw hf hC h) p

theorem actualMixedEnergy_continuous {Ω:Set E} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) :
    Continuous (actualMixedEnergy (N:=m+1) (d:=d) (ι:=κ) (Ω:=actualPhysicalProductDomain (m+1) Ω) hw hf hC h) :=
  columnProbeEnergy_continuous (actualEnergyProbes (N:=m+1) (d:=d) (Ω:=actualPhysicalProductDomain (m+1) Ω) hw hf hC h)

#print axioms mixedSearchValues_nonempty
#print axioms mixedSearchValues_nonneg
#print axioms actualMixedEnergy_continuous
end GarrigueFull
