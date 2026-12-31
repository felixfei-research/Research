import GarrigueColumnPurificationOnto

noncomputable section
open scoped ENNReal
open MeasureTheory Filter
namespace GarrigueFull
variable {X κ:Type*} [Countable κ] [DecidableEq κ] [MeasurableSpace X] {μ:Measure X}
local notation "L" => Lp ℂ 2 μ
local notation "K" => lp (fun _:κ=>ℂ) 2
local instance : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K

theorem purifyColumns_weightedIntegral (a:lp (fun _:κ=>L) 2) (W:X→ℝ≥0∞) (hW:AEMeasurable W μ) :
    weightedSquareLIntegral (μ:=μ) W (purifyColumns a)=∑' k,weightedSquareLIntegral (μ:=μ) W (a k) := by
  have he:∀ᵐ x ∂μ,‖purifyColumns a x‖ₑ^(2:ℝ)=∑' k,‖a k x‖ₑ^(2:ℝ) := by
    filter_upwards [purifyColumns_probability a,columnProbability_ae_finite a] with x hx hf
    rw [ENNReal.rpow_ofNat,←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _),hx]
    exact ENNReal.ofReal_toReal hf
  unfold weightedSquareLIntegral
  rw [lintegral_congr_ae (he.mono fun x hx=>by rw [hx])]
  simp_rw [←ENNReal.tsum_mul_left]
  exact lintegral_tsum (fun k=>hW.mul ((Lp.memLp (a k)).aestronglyMeasurable.enorm.pow_const _))

#print axioms purifyColumns_weightedIntegral
end GarrigueFull
