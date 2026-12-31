import GarriguePureSearchValues
import GarriguePureUpperRecovery
import GarriguePureEnergyClosure
import GarrigueAbstractSearchContinuity

set_option maxHeartbeats 1600000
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

theorem euclideanDensityRoot_sq_integrable {Ω:Set E} (r:R Ω) :
    Integrable (fun x:P=>euclideanDensityRoot r x^2) volume :=
  (memLp_two_iff_integrable_sq (euclideanDensityRoot_memLp r).aestronglyMeasurable).mp (euclideanDensityRoot_memLp r)

theorem pureSearch_upper {Ω:Set E} (hΩ:IsOpen Ω) {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤) (h:SmoothPotentialBound (H:=ℂ) volume w C)
    (r:ℕ→R Ω) (r₀:R Ω) (hr:Tendsto (fun n=>(r n).val) atTop (𝓝 r₀.val))
    (e:ℝ) (he:e∈pureSearchValues hw hf hC h r₀) :
    ∃ u:ℕ→ℝ,(∀ n,u n∈pureSearchValues hw hf hC h (r n)) ∧ Tendsto u atTop (𝓝 e) := by
  obtain ⟨p,hm,hρ,rfl⟩:=he
  obtain ⟨q,hqm,hqρ,hq⟩:=pure_upper_recovery hΩ r r₀ hr p hm hρ
  refine ⟨fun n=>actualPureEnergy hw hf hC h (q n),fun n=>⟨q n,hqm n,hqρ n,rfl⟩,?_⟩
  exact (actualPureEnergy_continuous (m:=m) (d:=d) (Ω:=Ω) hw hf hC h).continuousAt.tendsto.comp hq

theorem pureSearch_lower {Ω:Set E} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤) (h:SmoothPotentialBound (H:=ℂ) volume w C)
    (r:ℕ→R Ω) (r₀:R Ω) (hr:Tendsto (fun n=>(r n).val) atTop (𝓝 r₀.val))
    (φ:ℕ→ℕ) (hφ:StrictMono φ) (B:ℝ) (hB:0≤B) (u:ℕ→ℝ)
    (hu:∀ n,u n∈pureSearchValues hw hf hC h (r (φ n))) (hU:∀ n,u n≤B) :
    ∃ e∈pureSearchValues hw hf hC h r₀,e≤B := by
  choose p hm hρ hE using hu
  let a n:=euclideanDensityRoot (r (φ n))
  let a₀:=euclideanDensityRoot r₀
  have hconv:=euclideanDensityRoot_strong (fun n=>r (φ n)) r₀ (hr.comp hφ.tendsto_atTop)
  obtain ⟨v,hmV,hρV,hEV⟩:=pureEnergy_density_closed (N:=m+1) (d:=d) hw hf hC h p a a₀
    (fun n=>euclideanDensityRoot_measurable (r (φ n))) (euclideanDensityRoot_measurable r₀)
    (fun n=>euclideanDensityRoot_sq_integrable (r (φ n))) (euclideanDensityRoot_sq_integrable r₀) hρ hconv hm B hB
    (fun n=>(hE n).ge.trans (hU n)) ((m+2:ℕ):ℝ) (fun n=>(euclideanDensityRoot_mass (r (φ n))).le)
  exact ⟨actualPureEnergy hw hf hC h v,⟨v,hmV,hρV,rfl⟩,hEV⟩

theorem pureSearch_continuity {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty) {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤) (h:SmoothPotentialBound (H:=ℂ) volume w C)
    (r:ℕ→R Ω) (r₀:R Ω) (hr:Tendsto (fun n=>(r n).val) atTop (𝓝 r₀.val)) :
    Tendsto (fun n=>sInf (pureSearchValues hw hf hC h (r n))) atTop
      (𝓝 (sInf (pureSearchValues hw hf hC h r₀))) :=
  constrained_search_tendsto _ _ (fun n=>pureSearchValues_nonempty hΩ hne hw hf hC h (r n))
    (pureSearchValues_nonempty hΩ hne hw hf hC h r₀)
    (fun n=>pureSearchValues_nonneg hw hf hC h (r n)) (pureSearchValues_nonneg hw hf hC h r₀)
    (pureSearch_upper hΩ hw hf hC h r r₀ hr) (pureSearch_lower hw hf hC h r r₀ hr)

#print axioms pureSearch_upper
#print axioms pureSearch_lower
#print axioms pureSearch_continuity
end GarrigueFull
