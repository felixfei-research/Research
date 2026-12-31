import GarriguePhysicalTraceEnergy
import GarrigueMixedOperatorTraceSearch
import GarrigueMixedSearchContinuity
set_option maxHeartbeats 1500000
noncomputable section
open scoped ENNReal Topology BigOperators
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {m d:ℕ} {κ:Type*} 
local notation "E" => (Fin (d+1)→ℝ)
local notation "P" => PhysicalPoint d
local notation "Y" => PhysicalConfig d (m+1)
local notation "L" => Lp ℂ 2 (volume:Measure Y)
local notation "V" => (complexFermionGraph (N:=m+1) (d:=d))
local notation "X" => (Fin (m+2)→E)
local notation "R" => ActualDensityState m d

def originalPureForm {Ω:Set X} (w:E→ℝ) (z:V Ω) : ℝ :=
  physicalKinetic z+∑ j:EnergyPairIndex (m+1),
    (weightedSquareLIntegral (μ:=volume) (physicalPairWeight (fun x=>ENNReal.ofReal (w x)) j.val.1 j.val.2)
      (complexFermionValueMap Ω z)).toReal

def originalPureSearch {Ω:Set E} (w:E→ℝ) (r:R Ω) : Set ℝ :=
  {e|∃ p:V (actualPhysicalProductDomain (m+1) Ω),
    ‖euclideanFermionValueCLM (N:=m+1) (d:=d) (actualPhysicalProductDomain (m+1) Ω) p‖^2=1 ∧
    pureGraphDensity (N:=m+1) (d:=d) p=ᵐ[volume] (fun x:P=>euclideanDensityRoot r x^2) ∧ e=originalPureForm w p}

def originalMixedTraceSearch {Ω:Set E} (b:HilbertBasis κ ℂ L) (w:E→ℝ) (r:R Ω) : Set ℝ :=
  {e|∃ Γ:L→L[ℂ] L,Γ.IsPositive ∧ positiveTrace b Γ=1 ∧
    ∃ p:lp (fun _:κ=>V (actualPhysicalProductDomain (m+1) Ω)) 2,
      Γ=ensembleOperator (physicalGraphColumns (N:=m+1) (d:=d) p) ∧
      physicalColumnDensity (N:=m+1) (d:=d) p=ᵐ[volume] (fun x:P=>euclideanDensityRoot r x^2) ∧
      e=∑' j,originalPureForm w (p j)}

theorem originalPureSearch_eq {Ω:Set E} (w:E→ℝ) (hw:Measurable w)
    {C:ℝ≥0∞} (hC:C≠⊤) (h:SmoothPotentialBound (H:=ℂ) volume (fun x=>ENNReal.ofReal (w x)) C)
    (r:R Ω) :
    originalPureSearch w r=pureSearchValues (ENNReal.measurable_ofReal.comp hw) (Eventually.of_forall fun _=>ENNReal.ofReal_ne_top) hC h r := by
  have he (p:V (actualPhysicalProductDomain (m+1) Ω)) : originalPureForm w p=actualPureEnergy (ENNReal.measurable_ofReal.comp hw) (Eventually.of_forall fun _=>ENNReal.ofReal_ne_top) hC h p :=
    (actualPureEnergy_literal (N:=m+1) (d:=d) (ENNReal.measurable_ofReal.comp hw) (Eventually.of_forall fun _=>ENNReal.ofReal_ne_top) hC h p).symm
  simp only [originalPureSearch,pureSearchValues,he]

theorem originalMixedTraceSearch_eq {Ω:Set E} (b:HilbertBasis κ ℂ L) (w:E→ℝ) (hw:Measurable w)
    {C:ℝ≥0∞} (hC:C≠⊤) (h:SmoothPotentialBound (H:=ℂ) volume (fun x=>ENNReal.ofReal (w x)) C) (r:R Ω) :
    originalMixedTraceSearch b w r=physicalMixedTraceSearchValues b (ENNReal.measurable_ofReal.comp hw) (Eventually.of_forall fun _=>ENNReal.ofReal_ne_top) hC h r := by
  have he (p:V (actualPhysicalProductDomain (m+1) Ω)) : originalPureForm w p=actualPureEnergy (ENNReal.measurable_ofReal.comp hw) (Eventually.of_forall fun _=>ENNReal.ofReal_ne_top) hC h p :=
    (actualPureEnergy_literal (N:=m+1) (d:=d) (ENNReal.measurable_ofReal.comp hw) (Eventually.of_forall fun _=>ENNReal.ofReal_ne_top) hC h p).symm
  have hE (p:lp (fun _:κ=>V (actualPhysicalProductDomain (m+1) Ω)) 2) :
    (∑' j,originalPureForm w (p j))=actualMixedEnergy (N:=m+1) (d:=d) (ENNReal.measurable_ofReal.comp hw) (Eventually.of_forall fun _=>ENNReal.ofReal_ne_top) hC h p:=by
    simp_rw [he]
    exact (actualMixedEnergy_trace (N:=m+1) (d:=d) (ENNReal.measurable_ofReal.comp hw) (Eventually.of_forall fun _=>ENNReal.ofReal_ne_top) hC h p).symm
  simp only [originalMixedTraceSearch,physicalMixedTraceSearchValues,hE]

#print axioms originalPureSearch_eq
#print axioms originalMixedTraceSearch_eq
end GarrigueFull
