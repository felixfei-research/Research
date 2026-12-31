import GarrigueLiteralRealEnergy
set_option maxHeartbeats 1300000
noncomputable section
open scoped ENNReal
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing
section Generic
variable {Z:Type*} [MeasurableSpace Z] {μ:Measure Z}

theorem weightedReal_generic_integrable (g:Z→ℝ) (hg:Measurable g) (hpos:∀ᵐ x ∂μ,0≤g x) (u:Lp ℂ 2 μ)
    (hf:weightedSquareLIntegral (μ:=μ) (fun x=>ENNReal.ofReal (g x)) u≠⊤) :
    Integrable (fun x:Z=>g x*‖u x‖^2) μ := by
  refine ⟨hg.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable u).norm.pow 2),?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have he:(∫⁻ x:Z,ENNReal.ofReal ‖g x*‖u x‖^2‖ ∂μ)=weightedSquareLIntegral (μ:=μ) (fun x=>ENNReal.ofReal (g x)) u := by
    unfold weightedSquareLIntegral
    apply lintegral_congr_ae
    filter_upwards [hpos] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg hx (sq_nonneg _)),ENNReal.ofReal_mul hx,ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm_eq_enorm,ENNReal.rpow_ofNat]
  rw [he]
  exact lt_top_iff_ne_top.mpr hf
end Generic

variable {m d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (m+2)→E)
local notation "V" => (complexFermionGraph (N:=m+1) (d:=d))

theorem originalPair_integrable {Ω:Set X} (w:E→ℝ) (hw:Measurable w) (hpos:∀ᵐ x ∂volume,0≤w x)
    {C:ℝ≥0∞} (hC:C≠⊤) (h:SmoothPotentialBound (H:=ℂ) volume (fun x=>ENNReal.ofReal (w x)) C)
    (z:V Ω) (i j:Fin (m+2)) (hij:i≠j) :
    Integrable (fun x:X=>w (x i-x j)*‖complexFermionValueMap Ω z x‖^2) volume := by
  have hf:weightedSquareLIntegral (μ:=volume) (physicalPairWeight (fun x=>ENNReal.ofReal (w x)) i j) (complexFermionValueMap Ω z)≠⊤ := by
    change weightedSquareLIntegral (μ:=volume) (physicalPairWeight (ENNReal.ofReal ∘ w) i j) (complexFermionValueMap Ω z)≠⊤
    rw [←physicalGraphPairRoot_energy (ENNReal.measurable_ofReal.comp hw) (Eventually.of_forall fun _=>ENNReal.ofReal_ne_top) hC h i j hij z,ENNReal.rpow_ofNat]
    exact ENNReal.pow_ne_top enorm_ne_top
  exact weightedReal_generic_integrable (fun x:X=>w (x i-x j))
    (hw.comp ((measurable_pi_apply i).sub (measurable_pi_apply j)))
    (physical_pair_ae (fun x=>0≤w x) (measurableSet_le measurable_const hw) hpos i j hij) (complexFermionValueMap Ω z) hf

#print axioms originalPair_integrable
end GarrigueFull
