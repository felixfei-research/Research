import GarrigueOriginalFullContinuity
import GarrigueOriginalBasisExistence
set_option maxHeartbeats 1400000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {m d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "L" => Lp ℂ 2 (volume:Measure (PhysicalConfig d (m+1)))
local notation "R" => ActualDensityState m d

theorem original_garrigue_continuity_both {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty) (r₀:R Ω)
    (p:ℝ) (hp:OriginalPotentialExponent d p) (w wp wb:E→ℝ) (hw:Measurable w)
    (hwp:MemLp wp (ENNReal.ofReal p) volume) (hwb:MemLp wb ⊤ volume) (hdec:w=ᵐ[volume] fun x=>wp x+wb x) :
    Continuous (fun r:R Ω=>sInf (originalPureSearch w r)) ∧
      ∃ s:Set L,∃ b:HilbertBasis s ℂ L,Countable s ∧ Nonempty s ∧
        Continuous (fun r:R Ω=>sInf (originalMixedTraceSearch b w r)) := by
  refine ⟨original_garrigue_pure_continuity hΩ hne p hp w wp wb hw hwp hwb hdec,?_⟩
  obtain ⟨s,b,hc,hn⟩:=original_mixed_basis_exists hΩ hne r₀
  letI : Countable s:=hc
  letI : Nonempty s:=hn
  classical
  exact ⟨s,b,hc,hn,original_garrigue_mixed_continuity hΩ hne b p hp w wp wb hw hwp hwb hdec⟩

#print axioms original_garrigue_continuity_both
end GarrigueFull
