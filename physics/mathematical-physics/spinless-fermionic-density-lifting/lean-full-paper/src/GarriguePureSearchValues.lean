import GarriguePureStateDensity
import GarrigueActualConstrainedEnergy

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

def pureSearchValues {Ω:Set E} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (r:R Ω) : Set ℝ :=
  {e|∃ p:V (actualPhysicalProductDomain (m+1) Ω),
    ‖euclideanFermionValueCLM (N:=m+1) (d:=d) (actualPhysicalProductDomain (m+1) Ω) p‖^2=1 ∧
    pureGraphDensity (N:=m+1) (d:=d) p=ᵐ[volume] (fun x:P=>euclideanDensityRoot r x^2) ∧
    e=actualPureEnergy (N:=m+1) (d:=d) hw hf hC h p}

theorem pureSearchValues_nonempty {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty) {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (r:R Ω) :
    (pureSearchValues hw hf hC h r).Nonempty := by
  obtain ⟨s,hs⟩:=original_spinless_density_surjective hΩ hne (1:ℂ) (by simp) r
  let p:=pureGraphOfState s
  have hρ:=pureState_density_chart hΩ s
  rw [hs] at hρ
  exact ⟨actualPureEnergy hw hf hC h p,p,pureGraphOfState_mass s,hρ,rfl⟩

theorem pureSearchValues_nonneg {Ω:Set E} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (r:R Ω) :
    ∀ e∈pureSearchValues hw hf hC h r,0≤e := by
  rintro e ⟨p,hm,hρ,rfl⟩
  exact actualPureEnergy_nonneg hw hf hC h p

theorem actualPureEnergy_continuous {Ω:Set E} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) :
    Continuous (actualPureEnergy (N:=m+1) (d:=d) (Ω:=actualPhysicalProductDomain (m+1) Ω) hw hf hC h) := by
  unfold actualPureEnergy
  exact continuous_finset_sum _ (fun j _=>(actualEnergyProbes hw hf hC h j).continuous.norm.pow 2)

#print axioms pureSearchValues_nonempty
#print axioms pureSearchValues_nonneg
#print axioms actualPureEnergy_continuous
end GarrigueFull
