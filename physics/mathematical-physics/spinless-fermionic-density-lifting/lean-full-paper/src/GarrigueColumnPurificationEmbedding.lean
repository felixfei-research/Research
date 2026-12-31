import GarrigueColumnProbability

noncomputable section
open scoped ENNReal InnerProductSpace
open MeasureTheory Filter
namespace GarrigueFull
variable {X ι:Type*} [MeasurableSpace X] {μ:Measure X} [DecidableEq ι]
local notation "L" => Lp ℂ 2 μ
local notation "K" => lp (fun _:ι=>ℂ) 2
local notation "P" => Lp K 2 μ

def purifySingleCLM (i:ι) : L→L[ℂ] P :=
  (lp.singleContinuousLinearMap ℂ (fun _:ι=>ℂ) 2 i).compLpL 2 μ

theorem purifySingle_ae (i:ι) (f:L) :
    (purifySingleCLM i f:X→K)=ᵐ[μ] (fun x=>lp.single 2 i (f x)) :=
  (lp.singleContinuousLinearMap ℂ (fun _:ι=>ℂ) 2 i).coeFn_compLpL f

theorem purifySingle_norm (i:ι) (f:L) : ‖purifySingleCLM i f‖=‖f‖ := by
  have h : (∫⁻ x,‖purifySingleCLM i f x‖ₑ^(2:ℝ) ∂μ)=(∫⁻ x,‖f x‖ₑ^(2:ℝ) ∂μ) := by
    apply lintegral_congr_ae
    filter_upwards [purifySingle_ae i f] with x hx
    rw [hx,←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm,lp.norm_single (by norm_num)]
  rw [lp_square_lintegral,lp_square_lintegral,ENNReal.rpow_ofNat,ENNReal.rpow_ofNat,
    ←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _),
    ←ENNReal.ofReal_pow (norm_nonneg _)] at h
  have hsq := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp h
  nlinarith only [hsq,norm_nonneg (purifySingleCLM i f),norm_nonneg f]

def purifySingle (i:ι) : L→ₗᵢ[ℂ] P where
  toLinearMap:=(purifySingleCLM i).toLinearMap
  norm_map':=purifySingle_norm i

theorem purifySingle_orthogonal :
    OrthogonalFamily ℂ (fun _:ι=>L) (fun i=>purifySingle (μ:=μ) i) := by
  intro i j hij f g
  change ⟪purifySingleCLM i f,purifySingleCLM j g⟫_ℂ=0
  rw [L2.inner_def]
  calc
    _ = ∫ x,(0:ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [purifySingle_ae i f,purifySingle_ae j g] with x hf hg
      rw [hf,hg,lp.inner_single_left]
      simp [lp.single_apply,hij]
    _ = _ := by simp

#print axioms purifySingle_norm
#print axioms purifySingle_orthogonal
end GarrigueFull
