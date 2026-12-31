import BaurRellichComplex
import BaurPhysicalFriedrichs
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace BaurAnnulus
set_option maxHeartbeats 1800000

theorem baur_potential_axis_bound (B R:ℝ) {z:ℂ} (hR:‖z‖≤R) (v:ℂ) (hv:v=1∨v=Complex.I):
    |baurMagPotential B v z|≤|B| *R := by
  have hR0:0≤R:=(norm_nonneg z).trans hR
  rcases hv with rfl|rfl
  · simp [baurMagPotential,abs_mul,abs_div,abs_neg]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z |>.trans hR) (by positivity)).trans (by nlinarith [mul_nonneg (abs_nonneg B) hR0])
  · simp [baurMagPotential,abs_mul,abs_div]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z |>.trans hR) (by positivity)).trans (by nlinarith [mul_nonneg (abs_nonneg B) hR0])

theorem baur_magD_bound_plain (B R:ℝ) (hR:0<R) {f:ℂ→ℂ}
    (hs:∀ z,R≤‖z‖→f z=0) (v:ℂ) (hv:v=1∨v=Complex.I) (z:ℂ):
    ‖baurPlaneD f v z‖^2≤2*‖baurMagD B f v z‖^2+2*(|B| *R)^2*‖f z‖^2 := by
  have he:-Complex.I*baurPlaneD f v z=baurMagD B f v z-(baurMagPotential B v z:ℂ)*f z:=by rw [baur_mag_D_eq];ring
  have H:=norm_sub_le (baurMagD B f v z) ((baurMagPotential B v z:ℂ)*f z)
  rw [←he,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs] at H
  have hP:|baurMagPotential B v z| *‖f z‖≤|B| *R*‖f z‖:=by
    by_cases hz:‖z‖≤R
    · exact mul_le_mul_of_nonneg_right (baur_potential_axis_bound B R hz v hv) (norm_nonneg _)
    · rw [hs z (le_of_lt (lt_of_not_ge hz)),norm_zero,mul_zero,mul_zero]
  have H':‖baurPlaneD f v z‖≤‖baurMagD B f v z‖+|B| *R*‖f z‖:=by linarith
  have Hsq:=pow_le_pow_left₀ (norm_nonneg _) H' 2
  nlinarith [sq_nonneg (‖baurMagD B f v z‖-|B| *R*‖f z‖)]

theorem baur_magD_plain_integral_bound (B R:ℝ) (hR:0<R) {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f)
    (hc:HasCompactSupport f) (hs:∀ z,R≤‖z‖→f z=0):
    (∫ z:ℂ,‖baurPlaneD f 1 z‖^2)+(∫ z:ℂ,‖baurPlaneD f Complex.I z‖^2)≤
      2*baurMagEnergy (baurMagGraph B f)+4*(|B| *R)^2*baurMagMass (baurMagGraph B f) := by
  have hI(v:ℂ):Integrable (fun z:ℂ=>‖baurMagD B f v z‖^2):=
    (baur_mag_D_memLp hf hc B v).integrable_norm_pow (p:=2) (by norm_num)
  have hF:Integrable (fun z:ℂ=>‖f z‖^2):=(hf.continuous.memLp_of_hasCompactSupport hc (p:=2)).integrable_norm_pow (p:=2) (by norm_num)
  have H(v:ℂ)(hv:v=1∨v=Complex.I):(∫ z:ℂ,‖baurPlaneD f v z‖^2)≤
      2*(∫ z:ℂ,‖baurMagD B f v z‖^2)+2*(|B| *R)^2*(∫ z:ℂ,‖f z‖^2) := by
    rw [←integral_const_mul,←integral_const_mul,←integral_add ((hI v).const_mul _) (hF.const_mul _)]
    exact integral_mono ((baur_plane_D_memLp hf hc v).integrable_norm_pow (p:=2) (by norm_num))
      (((hI v).const_mul _).add (hF.const_mul _)) (baur_magD_bound_plain B R hR hs v hv)
  unfold baurMagEnergy baurMagMass baurMagGraph
  simp only
  rw [baur_plane_ToLp_square (baur_mag_D_memLp hf hc B 1),baur_plane_ToLp_square (baur_mag_D_memLp hf hc B Complex.I),
    baur_plane_ToLp_square (hf.continuous.memLp_of_hasCompactSupport hc)]
  linarith [H 1 (Or.inl rfl),H Complex.I (Or.inr rfl)]

#print axioms baur_magD_bound_plain
#print axioms baur_magD_plain_integral_bound
end BaurAnnulus
