import NeutralFrohlichActualCoulombParameters

/-! The literal distinct-centre Coulomb convolution (2.1):
∫ π^(-3/2)|x-a|^(-2) π^(-3/2)|x-b|^(-2) dx = |a-b|^(-1).
The diagonal centres are excluded only on a measure-zero set.
No integrability of the product is assumed. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal RealInnerProductSpace
namespace NeutralFrohlichGram

def rawCoulombPair (a b : PhysSpace) (x : PhysSpace) : ℝ :=
  (‖x-a‖^2)⁻¹*(‖x-b‖^2)⁻¹

theorem actual_feynman_complete_square (t : ℝ) (a b x : PhysSpace) :
    feynmanMix (‖x-a‖^2) (‖x-b‖^2) t =
      ‖x-((1-t) • a+t • b)‖^2+t*(1-t)*‖a-b‖^2 := by
  unfold feynmanMix
  rw [norm_sub_sq_real x a,norm_sub_sq_real x b,norm_sub_sq_real x ((1-t) • a+t • b),
    norm_sub_sq_real a b,norm_add_sq_real]
  simp only [inner_add_right,real_inner_smul_right,real_inner_smul_left,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem actual_raw_coulomb_pair_lintegral (a b : PhysSpace) (hab:a≠b) :
    (∫⁻ x,ENNReal.ofReal (rawCoulombPair a b x)) =
      ENNReal.ofReal (Real.pi^3/‖a-b‖) := by
  let ν : Measure ℝ:=volume.restrict (Ioo 0 1)
  let F (p : PhysSpace × ℝ) := ENNReal.ofReal ((feynmanMix (‖p.1-a‖^2) (‖p.1-b‖^2) p.2)⁻¹^2)
  have hF : Measurable F := by unfold F feynmanMix;fun_prop
  have hdist : 0<‖a-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hParam : ∀ᵐ x ∂(volume : Measure PhysSpace),ENNReal.ofReal (rawCoulombPair a b x)=
      ∫⁻ t,F (x,t) ∂ν := by
    have hna : ∀ᵐ x ∂(volume : Measure PhysSpace),x≠a := by rw [ae_iff]; simp
    have hnb : ∀ᵐ x ∂(volume : Measure PhysSpace),x≠b := by rw [ae_iff]; simp
    filter_upwards [hna,hnb] with x ha hb
    exact (actual_feynman_parameter_lintegral (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ha)) 2)
      (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hb)) 2)).symm
  have hT : ∀ᵐ t ∂ν,(∫⁻ x : PhysSpace,F (x,t)) =
      ENNReal.ofReal ((Real.pi^2/‖a-b‖)*(Real.sqrt (t*(1-t)))⁻¹) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    have hs : 0<Real.sqrt (t*(1-t)) :=
      Real.sqrt_pos.2 (mul_pos ht.1 (by linarith [ht.2]))
    let L := Real.sqrt (t*(1-t))*‖a-b‖
    have hL : 0<L := mul_pos hs hdist
    let c := (1-t) • a+t • b
    have hLsq : L^2=t*(1-t)*‖a-b‖^2 := by
      unfold L
      rw [mul_pow,Real.sq_sqrt (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le))]
    have he (x : PhysSpace) : F (x,t)=ENNReal.ofReal (regularizedCoulombSquare L (x-c)) := by
      unfold F regularizedCoulombSquare
      rw [actual_feynman_complete_square,hLsq]
    simp_rw [he]
    rw [lintegral_sub_right_eq_self (μ:=volume) (fun x=>ENNReal.ofReal (regularizedCoulombSquare L x)) c,
      actual_regularized_coulomb_square_lintegral L hL]
    congr 1
    unfold L
    field_simp [hs.ne',hdist.ne']
  have hbeta := actual_beta_half_integral
  have hIbeta : IntegrableOn (fun t : ℝ=>(Real.sqrt (t*(1-t)))⁻¹) (Ioo 0 1) := by
    by_contra hn
    rw [integral_undef hn] at hbeta
    exact Real.pi_ne_zero hbeta.symm
  calc
    _ = ∫⁻ x : PhysSpace,∫⁻ t,F (x,t) ∂ν := lintegral_congr_ae hParam
    _ = ∫⁻ p,F p ∂((volume : Measure PhysSpace).prod ν) := (lintegral_prod F hF.aemeasurable).symm
    _ = ∫⁻ t,(∫⁻ x : PhysSpace,F (x,t)) ∂ν := lintegral_prod_symm' F hF
    _ = ∫⁻ t,ENNReal.ofReal ((Real.pi^2/‖a-b‖)*(Real.sqrt (t*(1-t)))⁻¹) ∂ν := lintegral_congr_ae hT
    _ = ENNReal.ofReal (Real.pi^3/‖a-b‖) := by
      rw [←ofReal_integral_eq_lintegral_ofReal (hIbeta.const_mul (Real.pi^2/‖a-b‖))
        (Eventually.of_forall fun _=>by positivity),integral_const_mul,actual_beta_half_integral]
      congr 1
      ring

theorem actual_raw_coulomb_pair_integral (a b : PhysSpace) (hab:a≠b) :
    Integrable (rawCoulombPair a b) volume ∧
      (∫ x,rawCoulombPair a b x)=Real.pi^3/‖a-b‖ := by
  have hm : Measurable (rawCoulombPair a b) := by unfold rawCoulombPair;fun_prop
  have hn (x : PhysSpace) : 0≤rawCoulombPair a b x := by unfold rawCoulombPair;positivity
  have h := actual_raw_coulomb_pair_lintegral a b hab
  have hi : Integrable (rawCoulombPair a b) volume :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (Eventually.of_forall hn)).1
      (h.trans_ne ENNReal.ofReal_ne_top)
  rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)] at h
  exact ⟨hi,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hn) (by positivity)).1 h⟩

def physicalCoulombField (a x : PhysSpace) : ℝ :=
  (Real.pi*Real.sqrt Real.pi)⁻¹*(‖x-a‖^2)⁻¹

theorem actual_physical_coulomb_convolution (a b : PhysSpace) (hab:a≠b) :
    Integrable (fun x=>physicalCoulombField a x*physicalCoulombField b x) volume ∧
      (∫ x,physicalCoulombField a x*physicalCoulombField b x)=(dist a b)⁻¹ := by
  let c := (Real.pi*Real.sqrt Real.pi)⁻¹
  have h := actual_raw_coulomb_pair_integral a b hab
  have he : (fun x=>physicalCoulombField a x*physicalCoulombField b x) =
      fun x=>c^2*rawCoulombPair a b x := by
    funext x
    unfold physicalCoulombField rawCoulombPair c
    ring
  rw [he]
  refine ⟨h.1.const_mul _,?_⟩
  rw [integral_const_mul,h.2,dist_eq_norm]
  unfold c
  rw [mul_inv,pow_two]
  have hs : Real.sqrt Real.pi≠0:=ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hd : ‖a-b‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab)
  field_simp [hs,hd,Real.pi_ne_zero]
  nlinarith only [Real.sq_sqrt Real.pi_pos.le]

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_feynman_complete_square
#print axioms NeutralFrohlichGram.actual_raw_coulomb_pair_lintegral
#print axioms NeutralFrohlichGram.actual_raw_coulomb_pair_integral
#print axioms NeutralFrohlichGram.actual_physical_coulomb_convolution
