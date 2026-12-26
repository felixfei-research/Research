import NeutralFrohlichActualCoulombGaussian

/-! Literal ∫_{R³} (|x|²+lambda²)^(-2) dx = pi²/lambda via
nonnegative Laplace and Gaussian integrals. Tonelli precedes any
Bochner integral of the singular candidate. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal
namespace NeutralFrohlichGram

def regularizedCoulombSquare (L : ℝ) (x : PhysSpace) : ℝ :=
  (‖x‖^2+L^2)⁻¹^2

theorem actual_gamma_half_scaled_integral (L : ℝ) (hL:0<L) :
    (∫ t : ℝ in Ioi 0,(Real.sqrt t)⁻¹*Real.exp (-(L^2*t)))=Real.sqrt Real.pi/L := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=1/2) (r:=L^2)
    (by norm_num) (sq_pos_of_pos hL)
  have he : (∫ t : ℝ in Ioi 0,t^(1/2-1:ℝ)*Real.exp (-(L^2*t))) =
      ∫ t : ℝ in Ioi 0,(Real.sqrt t)⁻¹*Real.exp (-(L^2*t)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [show (1/2-1:ℝ)= -(1/2) by norm_num,Real.rpow_neg ht.le,←Real.sqrt_eq_rpow]
  rw [he,←Real.sqrt_eq_rpow,Real.Gamma_one_half_eq,Real.sqrt_div (by norm_num),Real.sqrt_one,
    Real.sqrt_sq_eq_abs,abs_of_pos hL,one_div,mul_comm] at h
  exact h

theorem actual_gamma_half_scaled_integrable (L : ℝ) (hL:0<L) :
    IntegrableOn (fun t : ℝ=>(Real.sqrt t)⁻¹*Real.exp (-(L^2*t))) (Ioi 0) := by
  by_contra hn
  have h:=actual_gamma_half_scaled_integral L hL
  rw [integral_undef hn] at h
  exact (ne_of_gt (by positivity : 0<Real.sqrt Real.pi/L)) h.symm

theorem actual_regularized_coulomb_square_lintegral (L : ℝ) (hL:0<L) :
    (∫⁻ x : PhysSpace,ENNReal.ofReal (regularizedCoulombSquare L x)) =
      ENNReal.ofReal (Real.pi^2/L) := by
  let μ:=volume.restrict (Ioi (0:ℝ))
  let F (p : PhysSpace × ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (p.2*Real.exp (-((‖p.1‖^2+L^2)*p.2)))
  have hF : Measurable F := by unfold F;fun_prop
  have h0 (x : PhysSpace) : ENNReal.ofReal (regularizedCoulombSquare L x) =
      ∫⁻ t,F (x,t) ∂μ := by
    unfold regularizedCoulombSquare F μ
    rw [ENNReal.ofReal_pow (inv_nonneg.mpr (by positivity : 0≤‖x‖^2+L^2))]
    exact (actual_laplace_square_lintegral (‖x‖^2+L^2) (by positivity)).symm
  have hInner : ∀ᵐ t ∂μ,(∫⁻ x : PhysSpace,F (x,t))=
      ENNReal.ofReal ((Real.pi*Real.sqrt Real.pi)*((Real.sqrt t)⁻¹*Real.exp (-(L^2*t)))) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have ht0 : 0<t := ht
    have hPt (x : PhysSpace) : F (x,t)=
        ENNReal.ofReal (t*Real.exp (-(L^2*t)))*ENNReal.ofReal (Real.exp (-t*‖x‖^2)) := by
      unfold F
      rw [←ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show -((‖x‖^2+L^2)*t)= -(L^2*t)+(-t*‖x‖^2) by ring,Real.exp_add]
      ring
    simp_rw [hPt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,actual_phys_gaussian_lintegral t ht0,
      ←ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.sqrt_div Real.pi_pos.le]
    have hst : 0<Real.sqrt t := Real.sqrt_pos.2 ht0
    have hsq := Real.sq_sqrt ht0.le
    have hp := Real.sq_sqrt Real.pi_pos.le
    field_simp [hst.ne']
    nlinarith only [hsq,hp]
  calc
    _ = ∫⁻ x : PhysSpace,∫⁻ t,F (x,t) ∂μ := lintegral_congr h0
    _ = ∫⁻ p,F p ∂((volume : Measure PhysSpace).prod μ) := (lintegral_prod_of_measurable F hF).symm
    _ = ∫⁻ t,(∫⁻ x : PhysSpace,F (x,t)) ∂μ := lintegral_prod_symm' F hF
    _ = ∫⁻ t,ENNReal.ofReal ((Real.pi*Real.sqrt Real.pi)*((Real.sqrt t)⁻¹*Real.exp (-(L^2*t)))) ∂μ :=
      lintegral_congr_ae hInner
    _ = ENNReal.ofReal (Real.pi^2/L) := by
      have hInt := (actual_gamma_half_scaled_integrable L hL).const_mul (Real.pi*Real.sqrt Real.pi)
      rw [←ofReal_integral_eq_lintegral_ofReal hInt ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono fun t ht=>by positivity)]
      rw [integral_const_mul,actual_gamma_half_scaled_integral L hL]
      congr 1
      field_simp [hL.ne']
      nlinarith only [Real.sq_sqrt Real.pi_pos.le]

theorem actual_regularized_coulomb_square_integral (L : ℝ) (hL:0<L) :
    Integrable (regularizedCoulombSquare L) volume ∧
    (∫ x,regularizedCoulombSquare L x)=Real.pi^2/L := by
  have hm : Measurable (regularizedCoulombSquare L) := by unfold regularizedCoulombSquare;fun_prop
  have hn : ∀ x,0≤regularizedCoulombSquare L x := fun _=>sq_nonneg _
  have h := actual_regularized_coulomb_square_lintegral L hL
  have hI : Integrable (regularizedCoulombSquare L) volume :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (Eventually.of_forall hn)).1
      (h.trans_ne ENNReal.ofReal_ne_top)
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hn)] at h
  exact ⟨hI,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hn) (by positivity)).1 h⟩

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_gamma_half_scaled_integral
#print axioms NeutralFrohlichGram.actual_gamma_half_scaled_integrable
#print axioms NeutralFrohlichGram.actual_regularized_coulomb_square_lintegral
#print axioms NeutralFrohlichGram.actual_regularized_coulomb_square_integral
