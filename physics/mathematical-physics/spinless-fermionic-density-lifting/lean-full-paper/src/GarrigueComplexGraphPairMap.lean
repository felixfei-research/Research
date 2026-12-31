import GarrigueComplexGraphKinetic
import GarrigueWeightedLinearRoot

set_option maxHeartbeats 1400000
noncomputable section
open scoped ENNReal
open MeasureTheory Filter Set Topology
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {N d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "L" => Lp ℂ 2 (volume:Measure X)
local notation "V" => complexFermionGraph
local notation "D" => (((d+1:ℕ):ℝ≥0∞)^2)

def physicalGraphPairRoot {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (i j:Fin (N+1)) (hij:i≠j)
    (z:V Ω) : L :=
  (physical_pairRoot_memLp hw hf hC h i j hij (complexFermionClass_H1 z)).toLp
    (fun x=>potentialWeightRoot (physicalPairWeight w i j) x • (complexFermionValueMap Ω z) x)

theorem physicalGraphPairRoot_ae {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (i j:Fin (N+1)) (hij:i≠j)
    (z:V Ω) :
    (physicalGraphPairRoot hw hf hC h i j hij z:X→ℂ)=ᵐ[volume]
      (fun x=>potentialWeightRoot (physicalPairWeight w i j) x • (complexFermionValueMap Ω z) x) :=
  MemLp.coeFn_toLp _

def physicalGraphPairRootLinear {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (i j:Fin (N+1)) (hij:i≠j) : V Ω→ₗ[ℂ] L :=
  weightedRootOnLinear (physicalPairWeight w i j) (complexFermionValueMap Ω)
    (fun z=>physical_pairRoot_memLp hw hf hC h i j hij (complexFermionClass_H1 z))

theorem physicalGraphPairRoot_energy {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (i j:Fin (N+1)) (hij:i≠j)
    (z:V Ω) :
    ‖physicalGraphPairRoot hw hf hC h i j hij z‖ₑ^(2:ℝ)=
      weightedSquareLIntegral (μ:=volume) (physicalPairWeight w i j) (complexFermionValueMap Ω z) :=
  weightedRootLp_norm _ (physical_pairWeight_finite hw hf i j hij) _ _

theorem physicalGraphPairRoot_bound {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (i j:Fin (N+1)) (hij:i≠j)
    (z:V Ω) :
    ‖physicalGraphPairRoot hw hf hC h i j hij z‖≤Real.sqrt ((C*(1+D)).toReal)*‖z‖ := by
  have he := physicalGraphPairRoot_energy hw hf hC h i j hij z
  have hB := physical_pairForm_H1 hw hf hC h i j hij (complexFermionClass_H1 z)
  have hG := complexFermionGraph_weighted_bound z («D»:=D) (by simp)
  have hT : ‖physicalGraphPairRoot hw hf hC h i j hij z‖ₑ^(2:ℝ)≤(C*(1+D))*‖z‖ₑ^(2:ℝ) := by
    rw [he]
    exact hB.trans ((mul_le_mul_left' hG C).trans_eq (by rw [mul_assoc]))
  have hfin : (C*(1+D))*‖z‖ₑ^(2:ℝ)≠⊤ := by
    rw [ENNReal.rpow_ofNat]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (by simp)) (ENNReal.pow_ne_top enorm_ne_top)
  have hR := ENNReal.toReal_mono hfin hT
  simp only [ENNReal.rpow_ofNat,ENNReal.toReal_pow,toReal_enorm,ENNReal.toReal_mul] at hR
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.toReal_mul]
  exact hR

def physicalGraphPairCLM {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (i j:Fin (N+1)) (hij:i≠j) : V Ω→L[ℂ] L :=
  (physicalGraphPairRootLinear hw hf hC h i j hij).mkContinuous
    (Real.sqrt ((C*(1+D)).toReal)) (physicalGraphPairRoot_bound hw hf hC h i j hij)

#print axioms physicalGraphPairRoot_ae
#print axioms physicalGraphPairRoot_energy
#print axioms physicalGraphPairRoot_bound
#print axioms physicalGraphPairCLM
end GarrigueFull
