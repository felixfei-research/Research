import GarrigueOriginalLiteralSearch
import GarrigueOriginalRealPotential
import GarriguePhysicalCountableBasis
set_option maxHeartbeats 2000000
noncomputable section
open scoped ENNReal Topology BigOperators
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {m d:ℕ} {κ:Type*} [Countable κ] [DecidableEq κ] [Nonempty κ]
local notation "E" => (Fin (d+1)→ℝ)
local notation "P" => PhysicalPoint d
local notation "Y" => PhysicalConfig d (m+1)
local notation "L" => Lp ℂ 2 (volume:Measure Y)
local notation "R" => ActualDensityState m d

theorem original_garrigue_pure_continuity {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty)
    (p:ℝ) (hp:OriginalPotentialExponent d p) (w wp wb:E→ℝ) (hw:Measurable w)
    (hwp:MemLp wp (ENNReal.ofReal p) volume) (hwb:MemLp wb ⊤ volume) (hdec:w=ᵐ[volume] fun x=>wp x+wb x) :
    Continuous (fun r:R Ω=>sInf (originalPureSearch w r)) := by
  obtain ⟨C,hC,h⟩:=original_realPotential_smoothBound (H:=ℂ) p hp w wp wb hw hwp hwb hdec
  apply continuous_iff_seqContinuous.mpr
  intro r r₀ hr
  simp_rw [originalPureSearch_eq w hw hC h]
  exact pureSearch_continuity hΩ hne (ENNReal.measurable_ofReal.comp hw) (Eventually.of_forall fun _=>ENNReal.ofReal_ne_top) hC h r r₀ (continuous_subtype_val.tendsto r₀ |>.comp hr)

theorem original_garrigue_mixed_continuity {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty)
    (b:HilbertBasis κ ℂ L) (p:ℝ) (hp:OriginalPotentialExponent d p) (w wp wb:E→ℝ) (hw:Measurable w)
    (hwp:MemLp wp (ENNReal.ofReal p) volume) (hwb:MemLp wb ⊤ volume) (hdec:w=ᵐ[volume] fun x=>wp x+wb x) :
    Continuous (fun r:R Ω=>sInf (originalMixedTraceSearch b w r)) := by
  obtain ⟨C,hC,h⟩:=original_realPotential_smoothBound (H:=ℂ) p hp w wp wb hw hwp hwb hdec
  apply continuous_iff_seqContinuous.mpr
  intro r r₀ hr
  simp_rw [originalMixedTraceSearch_eq b w hw hC h,physicalMixedTraceSearch_eq]
  exact mixedSearch_continuity hΩ hne (ENNReal.measurable_ofReal.comp hw) (Eventually.of_forall fun _=>ENNReal.ofReal_ne_top) hC h b r r₀ (continuous_subtype_val.tendsto r₀ |>.comp hr)

#print axioms original_garrigue_pure_continuity
#print axioms original_garrigue_mixed_continuity
end GarrigueFull
