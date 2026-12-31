import LLLLandauSquare
namespace LLLCharge
noncomputable section
open MeasureTheory Complex

def landauSmoothMass (L : ℝ) (f : ℝ × ℝ → ℂ) : ℝ :=
  ∫ p, ‖f p‖^2 ∂landauSquareMeasure L

def landauSmoothEnergy (L : ℝ) (f : ℝ × ℝ → ℂ) : ℝ :=
  ∫ p, ‖landauDx f p‖^2 + ‖magneticY p.1 (f p) (landauDy f p)‖^2 ∂landauSquareMeasure L

def landauSmoothFirstEnergy (L : ℝ) (f : ℝ × ℝ → ℂ) : ℝ :=
  ∫ p, ‖landauFirst p.1 (f p) (landauDx f p) (landauDy f p)‖^2 ∂landauSquareMeasure L

theorem landau_smooth_square_identity {f : ℝ × ℝ → ℂ} {L : ℝ} (hL : 0≤L)
    (hf : ContDiff ℝ 2 f) (ht : landauTwisted L f) :
      landauSmoothFirstEnergy L f = landauSmoothEnergy L f - landauSmoothMass L f := by
  have hD := hf.differentiable (by norm_num : (1:WithTop ℕ∞)≤2)
  have hx := landauJx_c1 hf
  have hy := landauJy_c1 hf
  have Zx := landau_integral_pdx_zero hx hL (landau_current_boundary_x hD ht)
  have Zy := landau_integral_pdy_zero hy hL (landau_current_boundary_y hD ht)
  let A : ℝ × ℝ → ℝ := fun p => ‖landauDx f p‖^2 + ‖magneticY p.1 (f p) (landauDy f p)‖^2
  let B : ℝ × ℝ → ℝ := fun p => ‖f p‖^2
  have hdX := (landau_partial_x_contDiff hf).continuous
  have hdY := (landau_partial_y_contDiff hf).continuous
  have hmag : Continuous (fun p : ℝ × ℝ => magneticY p.1 (f p) (landauDy f p)) := by
    unfold magneticY
    exact hdY.add ((continuous_const.mul (Complex.ofRealCLM.continuous.comp continuous_fst)).mul hf.continuous)
  have Ia : Integrable A (landauSquareMeasure L) :=
    landau_square_integrable ((hdX.norm.pow 2).add (hmag.norm.pow 2)) L
  have Ib : Integrable B (landauSquareMeasure L) :=
    landau_square_integrable (hf.continuous.norm.pow 2) L
  have Ix := landau_square_integrable (landau_pdx_cont hx) L
  have Iy := landau_square_integrable (landau_pdy_cont hy) L
  unfold landauSmoothFirstEnergy landauSmoothEnergy landauSmoothMass
  change (∫ p, ‖landauFirst p.1 (f p) (landauDx f p) (landauDy f p)‖^2 ∂landauSquareMeasure L) =
    (∫ p, A p ∂landauSquareMeasure L) - ∫ p, B p ∂landauSquareMeasure L
  have E : (∫ p, ‖landauFirst p.1 (f p) (landauDx f p) (landauDy f p)‖^2 ∂landauSquareMeasure L) =
    ∫ p, A p-B p+landauPdx (landauJx f) p-landauPdy (landauJy f) p ∂landauSquareMeasure L := by
    apply integral_congr_ae
    filter_upwards with p
    obtain ⟨x,y⟩ := p
    rw [landau_actual_current_curl hf x y,landau_pdx_deriv hx,landau_pdy_deriv hy]
  rw [E]
  have ES := integral_sub ((Ia.sub Ib).add Ix) Iy
  have EA := integral_add (Ia.sub Ib) Ix
  have EB := integral_sub Ia Ib
  simp only [Pi.add_apply,Pi.sub_apply] at ES EA EB
  rw [ES,EA,EB,Zx,Zy]
  ring

theorem landau_smooth_ground_bound {f : ℝ × ℝ → ℂ} {L : ℝ} (hL : 0≤L)
    (hf : ContDiff ℝ 2 f) (ht : landauTwisted L f) :
    landauSmoothMass L f ≤ landauSmoothEnergy L f := by
  have H := landau_smooth_square_identity hL hf ht
  have hp : 0≤landauSmoothFirstEnergy L f := integral_nonneg (fun _ => sq_nonneg _)
  linarith

#print axioms landau_smooth_square_identity
#print axioms landau_smooth_ground_bound
end
end LLLCharge
