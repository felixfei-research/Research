import GarrigueMixedSearchValues
import GarrigueMixedUpperRecovery
import GarrigueMixedEnergyClosure
import GarriguePureSearchContinuity

set_option maxHeartbeats 1800000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {m d:ℕ} {κ:Type*} [Countable κ] [DecidableEq κ] [Nonempty κ]
local notation "E" => (Fin (d+1)→ℝ)
local notation "P" => PhysicalPoint d
local notation "Y" => PhysicalConfig d (m+1)
local notation "L" => Lp ℂ 2 (volume:Measure Y)
local notation "V" => (complexFermionGraph (N:=m+1) (d:=d))
local notation "R" => ActualDensityState m d

theorem mixedSearch_upper {Ω:Set E} (hΩ:IsOpen Ω) {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤) (h:SmoothPotentialBound (H:=ℂ) volume w C)
    (r:ℕ→R Ω) (r₀:R Ω) (hr:Tendsto (fun n=>(r n).val) atTop (𝓝 r₀.val))
    (e:ℝ) (he:e∈mixedSearchValues (κ:=κ) hw hf hC h r₀) :
    ∃ u:ℕ→ℝ,(∀ n,u n∈mixedSearchValues (κ:=κ) hw hf hC h (r n)) ∧ Tendsto u atTop (𝓝 e) := by
  obtain ⟨p,hm,hρ,rfl⟩:=he
  obtain ⟨q,hqm,hqρ,hq⟩:=mixed_upper_recovery hΩ r r₀ hr p hm hρ
  refine ⟨fun n=>actualMixedEnergy hw hf hC h (q n),fun n=>⟨q n,hqm n,hqρ n,rfl⟩,?_⟩
  exact (actualMixedEnergy_continuous (m:=m) (d:=d) (κ:=κ) (Ω:=Ω) hw hf hC h).continuousAt.tendsto.comp hq

theorem mixedSearch_lower {Ω:Set E} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤) (h:SmoothPotentialBound (H:=ℂ) volume w C)
    (r:ℕ→R Ω) (r₀:R Ω) (hr:Tendsto (fun n=>(r n).val) atTop (𝓝 r₀.val))
    (b:HilbertBasis κ ℂ L) (φ:ℕ→ℕ) (hφ:StrictMono φ) (B:ℝ) (hB:0≤B) (u:ℕ→ℝ)
    (hu:∀ n,u n∈mixedSearchValues (κ:=κ) hw hf hC h (r (φ n))) (hU:∀ n,u n≤B) :
    ∃ e∈mixedSearchValues (κ:=κ) hw hf hC h r₀,e≤B := by
  choose p hm hρ hE using hu
  let a n:=euclideanDensityRoot (r (φ n))
  let a₀:=euclideanDensityRoot r₀
  have hconv:=euclideanDensityRoot_strong (fun n=>r (φ n)) r₀ (hr.comp hφ.tendsto_atTop)
  obtain ⟨v,hmV,hρV,hEV⟩:=mixedEnergy_density_closed (N:=m+1) (d:=d) (ι:=κ) (κ:=κ) hw hf hC h p a a₀
    (fun n=>euclideanDensityRoot_measurable (r (φ n))) (euclideanDensityRoot_measurable r₀)
    (fun n=>euclideanDensityRoot_sq_integrable (r (φ n))) (euclideanDensityRoot_sq_integrable r₀) hρ hconv hm B hB
    (fun n=>(hE n).ge.trans (hU n)) ((m+2:ℕ):ℝ) (fun n=>(euclideanDensityRoot_mass (r (φ n))).le) b
  exact ⟨actualMixedEnergy hw hf hC h v,⟨v,hmV,hρV,rfl⟩,hEV⟩

theorem mixedSearch_continuity {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty) {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤) (h:SmoothPotentialBound (H:=ℂ) volume w C)
    (b:HilbertBasis κ ℂ L) (r:ℕ→R Ω) (r₀:R Ω) (hr:Tendsto (fun n=>(r n).val) atTop (𝓝 r₀.val)) :
    Tendsto (fun n=>sInf (mixedSearchValues (κ:=κ) hw hf hC h (r n))) atTop
      (𝓝 (sInf (mixedSearchValues (κ:=κ) hw hf hC h r₀))) :=
  constrained_search_tendsto _ _ (fun n=>mixedSearchValues_nonempty hΩ hne hw hf hC h (r n))
    (mixedSearchValues_nonempty hΩ hne hw hf hC h r₀)
    (fun n=>mixedSearchValues_nonneg hw hf hC h (r n)) (mixedSearchValues_nonneg hw hf hC h r₀)
    (mixedSearch_upper hΩ hw hf hC h r r₀ hr) (mixedSearch_lower hw hf hC h r r₀ hr b)

#print axioms mixedSearch_upper
#print axioms mixedSearch_lower
#print axioms mixedSearch_continuity
end GarrigueFull
