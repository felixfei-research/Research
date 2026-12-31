import GarrigueAllDimensionPotential
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Order.LiminfLimsup

noncomputable section
open scoped ENNReal NNReal Topology
open MeasureTheory Filter Set
namespace GarrigueFull
variable {X H:Type*} [MeasurableSpace X] {μ:Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def weightedSquareLIntegral (w:X→ℝ≥0∞) (u:X→H) : ℝ≥0∞ :=
  ∫⁻ x,w x*‖u x‖ₑ^(2:ℝ) ∂μ

theorem lp_square_lintegral (u:Lp H 2 μ) :
    (∫⁻ x,‖u x‖ₑ^(2:ℝ) ∂μ) = ‖u‖ₑ^(2:ℝ) := by
  rw [Lp.enorm_def,eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp),
    ENNReal.toReal_ofNat,← ENNReal.rpow_mul]
  norm_num

theorem weightedSquare_ae_congr (w:X→ℝ≥0∞) {u v:X→H} (h:u=ᵐ[μ]v) :
    weightedSquareLIntegral (μ:=μ) w u=weightedSquareLIntegral (μ:=μ) w v :=
  lintegral_congr_ae (h.mono fun x hx=>by simp only [hx])

theorem weightedSquareLp_fatou_bound (w:X→ℝ≥0∞) (hw:AEMeasurable w μ)
    (hfin:∀ᵐ x ∂μ,w x≠⊤)
    (u:ℕ→Lp H 2 μ) (v:Lp H 2 μ) (h:Tendsto u atTop (𝓝 v))
    (B:ℕ→ℝ≥0∞) (b:ℝ≥0∞) (hB:Tendsto B atTop (𝓝 b))
    (hbd:∀ n,weightedSquareLIntegral (μ:=μ) w (u n)≤B n) :
    weightedSquareLIntegral (μ:=μ) w v≤b := by
  obtain ⟨φ,hφ,hAE⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  let F (n:ℕ) (x:X) := w x*‖u (φ n) x‖ₑ^(2:ℝ)
  have hM n : AEMeasurable (F n) μ :=
    hw.mul ((Lp.memLp (u (φ n))).aestronglyMeasurable.enorm.pow_const _)
  have hPt : ∀ᵐ x ∂μ, liminf (fun n=>F n x) atTop=w x*‖v x‖ₑ^(2:ℝ) := by
    filter_upwards [hAE,hfin] with x hx hf
    have hNorm := hx.norm.pow 2
    have hi := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hNorm
    have hI : Tendsto (fun n=>‖u (φ n) x‖ₑ^(2:ℝ)) atTop (𝓝 (‖v x‖ₑ^(2:ℝ))) := by
      change Tendsto (fun n=>ENNReal.ofReal (‖u (φ n) x‖^2)) atTop (𝓝 (ENNReal.ofReal (‖v x‖^2))) at hi
      simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm,ENNReal.rpow_ofNat] using hi
    exact (ENNReal.Tendsto.const_mul hI (Or.inr hf)).liminf_eq
  have hb := hB.comp hφ.tendsto_atTop
  calc
    _ = ∫⁻ x,liminf (fun n=>F n x) atTop ∂μ := (lintegral_congr_ae hPt).symm
    _ ≤ liminf (fun n=>∫⁻ x,F n x ∂μ) atTop := lintegral_liminf_le' hM
    _ ≤ liminf (B ∘ φ) atTop := liminf_le_liminf (Eventually.of_forall fun n=>hbd (φ n))
    _ = b := hb.liminf_eq

#print axioms lp_square_lintegral
#print axioms weightedSquare_ae_congr
#print axioms weightedSquareLp_fatou_bound
end GarrigueFull
