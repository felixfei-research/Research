import GarriguePhysicalCovariance
import GarrigueProbeEnergySum
import GarrigueActualMixedEnergy
set_option maxHeartbeats 2000000
noncomputable section
open scoped ENNReal BigOperators
open MeasureTheory Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ} {ι κ:Type*}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "V" => (complexFermionGraph (N:=N) (d:=d))
theorem actualPureEnergy_literal {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (p:V Ω) :
    actualPureEnergy hw hf hC h p=physicalKinetic p+
      ∑ j:EnergyPairIndex N,(weightedSquareLIntegral (μ:=volume) (physicalPairWeight w j.val.1 j.val.2) (complexFermionValueMap Ω p)).toReal := by
  unfold actualPureEnergy
  rw [Fintype.sum_sum_type]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have he:=congrArg ENNReal.toReal (physicalGraphPairRoot_energy hw hf hC h j.val.1 j.val.2 (ne_of_lt j.property) p)
  change ‖physicalGraphPairRoot hw hf hC h j.val.1 j.val.2 (ne_of_lt j.property) p‖^2=_
  simpa only [ENNReal.rpow_ofNat,ENNReal.toReal_pow,toReal_enorm] using he

theorem actualMixedEnergy_trace {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (p:lp (fun _:ι=>V Ω) 2) :
    actualMixedEnergy (N:=N) (d:=d) (Ω:=Ω) hw hf hC h p=∑' j,actualPureEnergy (N:=N) (d:=d) (Ω:=Ω) hw hf hC h (p j) :=
  (columnProbeEnergy_tsum («V»:=V Ω) (K:=Lp ℂ 2 (volume:Measure X)) (actualEnergyProbes (N:=N) (d:=d) (Ω:=Ω) hw hf hC h) p).symm

#print axioms actualPureEnergy_literal
#print axioms actualMixedEnergy_trace
end GarrigueFull
