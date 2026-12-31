import GarrigueOriginalLiteralSearch
import GarrigueColumnNormTransfer
import GarriguePhysicalPairAE
set_option maxHeartbeats 1500000
noncomputable section
open scoped ENNReal BigOperators
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing
section Generic
variable {Z:Type*} [MeasurableSpace Z] {μ:Measure Z}

theorem weightedReal_generic (g:Z→ℝ) (hg:Measurable g) (hpos:∀ᵐ x ∂μ,0≤g x) (u:Lp ℂ 2 μ) :
    (weightedSquareLIntegral (μ:=μ) (fun x=>ENNReal.ofReal (g x)) u).toReal =
    ∫ x:Z,g x*‖u x‖^2 ∂μ := by
  have hnn : ∀ᵐ x ∂μ,0≤g x*‖u x‖^2:=hpos.mono fun x hx=>mul_nonneg hx (sq_nonneg _)
  have hm : AEStronglyMeasurable (fun x:Z=>g x*‖u x‖^2) μ:=
    hg.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable u).norm.pow 2)
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
  unfold weightedSquareLIntegral
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hpos] with x hx
  rw [ENNReal.ofReal_mul hx,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm,ENNReal.rpow_ofNat]
end Generic

variable {m d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (m+2)→E)
local notation "V" => (complexFermionGraph (N:=m+1) (d:=d))
local notation "I" => (Fin (m+2)×Fin (d+1))

theorem weightedReal_lintegral_eq {Ω:Set X} (w:E→ℝ) (hw:Measurable w) (hpos:∀ᵐ x ∂volume,0≤w x)
    (z:V Ω) (i j:Fin (m+2)) (hij:i≠j) :
    (weightedSquareLIntegral (μ:=volume) (physicalPairWeight (fun x=>ENNReal.ofReal (w x)) i j) (complexFermionValueMap Ω z)).toReal =
    ∫ x:X,w (x i-x j)*‖complexFermionValueMap Ω z x‖^2 :=
  weightedReal_generic (fun x:X=>w (x i-x j)) (hw.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))) (physical_pair_ae (fun x=>0≤w x) (measurableSet_le measurable_const hw) hpos i j hij) (complexFermionValueMap Ω z)

theorem originalPureForm_real_integrals {Ω:Set X} (w:E→ℝ) (hw:Measurable w) (hpos:∀ᵐ x ∂volume,0≤w x) (z:V Ω) :
    originalPureForm w z=
      (∑ i:I,∫ x:X,‖complexFermionJetMap Ω i z x‖^2)+
      ∑ j:EnergyPairIndex (m+1),∫ x:X,w (x j.val.1-x j.val.2)*‖complexFermionValueMap Ω z x‖^2 := by
  unfold originalPureForm physicalKinetic
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    exact (Lp_square_integral_real (complexFermionJetMap Ω i z)).symm
  · apply Finset.sum_congr rfl
    intro j _
    exact weightedReal_lintegral_eq w hw hpos z j.val.1 j.val.2 (ne_of_lt j.property)

#print axioms weightedReal_lintegral_eq
#print axioms originalPureForm_real_integrals
end GarrigueFull
