import BaurPolarFourierProjection
import BaurMagneticWeakGraph
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology ENNReal
namespace BaurAnnulus
set_option maxHeartbeats 1600000

def baurSignedSlope (B:ℝ) (m:ℤ) (r:ℝ) := (m:ℝ)/r-B*r/2
def baurPolarMagθ (B:ℝ) (f:ℂ→ℂ) (r θ:ℝ) :=
  (-Complex.I/(r:ℂ))*baurPolarDθ f r θ+((B*r/2:ℝ):ℂ)*baurPolar f r θ

def baurModeEnergy (B:ℝ) (f:ℂ→ℂ) (m:ℤ) (r:ℝ) :=
  ‖baurModeCoeffD f m r‖^2+(baurSignedSlope B m r)^2*‖baurModeCoeff f m r‖^2

theorem baur_polar_mag_theta_coeff {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (B:ℝ) (m:ℤ) {r:ℝ} (hr:0<r):
    baurCircleCoeff (baurPolarMagθ B f r) m = -(baurSignedSlope B m r:ℂ)*baurModeCoeff f m r := by
  have hD : Continuous (baurPolarDθ f r) := (baur_polar_dtheta_cont hf).comp (continuous_const.prodMk continuous_id : Continuous (fun θ:ℝ=>(r,θ)))
  have hF : Continuous (baurPolar f r) := (baur_polar_cont hf.continuous).comp (continuous_const.prodMk continuous_id : Continuous (fun θ:ℝ=>(r,θ)))
  change baurCircleCoeff ((fun θ=>(-Complex.I/(r:ℂ))*baurPolarDθ f r θ)+
    (fun θ=>((B*r/2:ℝ):ℂ)*baurPolar f r θ)) m=_
  rw [baur_circle_coeff_add (continuous_const.mul hD) (continuous_const.mul hF),
    baur_circle_coeff_mul_const,baur_circle_coeff_mul_const,baur_mode_theta_coeff hf]
  unfold baurModeCoeff baurSignedSlope
  push_cast
  have hrC : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  field_simp
  ring_nf
  simp [Complex.I_sq]

theorem baur_polar_energy_identity (B:ℝ) (f:ℂ→ℂ) (r θ:ℝ) (hr:0<r):
    actualMagneticEnergyDensity B f (actualPolarPoint r θ)=
      ‖baurPolarDr f r θ‖^2+‖baurPolarMagθ B f r θ‖^2 := by
  have hcross := actual_magnetic_cross_rotation B f f (actualPolarPoint r θ) (actualRadialUnit θ) (actual_radial_unit_norm θ)
  rw [actual_magnetic_self] at hcross
  have hR : actualMagneticDirectional B f (actualPolarPoint r θ) (actualRadialUnit θ)=
      -Complex.I*baurPolarDr f r θ := by
    unfold actualMagneticDirectional baurPolarDr
    rw [actual_polar_gauge_radial]
    simp
  have hT : actualMagneticDirectional B f (actualPolarPoint r θ) (Complex.I*actualRadialUnit θ)=
      baurPolarMagθ B f r θ := by
    unfold actualMagneticDirectional baurPolarMagθ baurPolarDθ baurPolar
    rw [actual_polar_gauge_tangent]
    have hv : (r:ℂ)*Complex.I*actualRadialUnit θ = r • (Complex.I*actualRadialUnit θ) := by simp [Complex.real_smul,mul_assoc]
    rw [hv,map_smul]
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_div]
    have hrC : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
    field_simp
  rw [hR,hT,Complex.conj_mul',Complex.conj_mul',norm_mul] at hcross
  simp only [norm_neg,Complex.norm_I,one_mul] at hcross
  exact_mod_cast hcross

theorem baur_polar_circle_mass (f:ℂ→ℂ) (hf:Continuous f) (r:ℝ):
    Summable (fun m:ℤ=>‖baurModeCoeff f m r‖^2) ∧
    (∑' m:ℤ,‖baurModeCoeff f m r‖^2) =
      (1/(2*Real.pi))*(∫ θ,‖baurPolar f r θ‖^2 ∂baurCircleMeasure) :=
  baur_circle_parseval (baurPolar f r) ((baur_polar_cont hf).comp (continuous_const.prodMk continuous_id))

theorem baur_polar_circle_energy {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (B:ℝ) (r:ℝ) (hr:0<r):
    Summable (fun m:ℤ=>baurModeEnergy B f m r) ∧
    (∑' m:ℤ,baurModeEnergy B f m r)=
      (1/(2*Real.pi))*(∫ θ,actualMagneticEnergyDensity B f (actualPolarPoint r θ) ∂baurCircleMeasure) := by
  have hD : Continuous (baurPolarDr f r) := (baur_polar_dr_contDiff hf).continuous.comp (continuous_const.prodMk continuous_id)
  have hT : Continuous (baurPolarMagθ B f r) := by
    unfold baurPolarMagθ
    exact (continuous_const.mul ((baur_polar_dtheta_cont hf).comp (continuous_const.prodMk continuous_id))).add
      (continuous_const.mul ((baur_polar_cont hf.continuous).comp (continuous_const.prodMk continuous_id)))
  have H1:=baur_circle_parseval (baurPolarDr f r) hD
  have H2:=baur_circle_parseval (baurPolarMagθ B f r) hT
  have hEq (m:ℤ): ‖baurCircleCoeff (baurPolarMagθ B f r) m‖^2 =
      (baurSignedSlope B m r)^2*‖baurModeCoeff f m r‖^2 := by
    rw [baur_polar_mag_theta_coeff hf B m hr,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  have hRe : (fun m:ℤ=>baurModeEnergy B f m r) =
      (fun m:ℤ=>‖baurCircleCoeff (baurPolarDr f r) m‖^2+‖baurCircleCoeff (baurPolarMagθ B f r) m‖^2) := by
    funext m
    simp only [baurModeEnergy,baurModeCoeffD,hEq]
  rw [hRe]
  refine ⟨H1.1.add H2.1,?_⟩
  rw [H1.1.tsum_add H2.1,H1.2,H2.2]
  simp_rw [baur_polar_energy_identity B f r _ hr]
  have hI1 : Integrable (fun θ=>‖baurPolarDr f r θ‖^2) baurCircleMeasure :=
    ((hD.norm.pow 2).intervalIntegrable (-Real.pi) Real.pi).1
  have hI2 : Integrable (fun θ=>‖baurPolarMagθ B f r θ‖^2) baurCircleMeasure :=
    ((hT.norm.pow 2).intervalIntegrable (-Real.pi) Real.pi).1
  rw [integral_add hI1 hI2]
  ring

#print axioms baur_polar_mag_theta_coeff
#print axioms baur_polar_energy_identity
#print axioms baur_polar_circle_mass
#print axioms baur_polar_circle_energy
end BaurAnnulus
