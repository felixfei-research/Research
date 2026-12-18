import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Set MeasureTheory Filter
open scoped Topology
namespace MuellerPair

abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
noncomputable def normalizedDilation {d : ℕ} (ε : ℝ) (h : Euc d → ℝ) (r : Euc d) :=
  ε^(-(d:ℝ)/2) * h (ε⁻¹ • r)

theorem euclidean_volume_change_inv {d : ℕ} (f : Euc d→ℝ) {ε : ℝ} (hε : 0<ε) :
    (∫ r,f (ε⁻¹ • r))=ε^d*(∫ r,f r) := by
  rw [Measure.integral_comp_inv_smul volume f ε,finrank_euclideanSpace_fin,
    abs_of_nonneg (pow_nonneg hε.le _),smul_eq_mul]

theorem amplitude_square_times_volume (d : ℕ) {ε : ℝ} (hε : 0<ε) :
    (ε^(-(d:ℝ)/2))^2*ε^d=1 := by
  rw [←Real.rpow_two (ε ^ (-(d:ℝ)/2)),←Real.rpow_mul hε.le,
    show (-(d:ℝ)/2)*2= -(d:ℝ) by ring,Real.rpow_neg hε.le,Real.rpow_natCast]
  exact inv_mul_cancel₀ (pow_ne_zero _ hε.ne')

theorem raw_dilation_sq {d : ℕ} (f : Euc d→ℝ) {ε : ℝ} (hε : 0<ε) :
    (∫ r,normalizedDilation ε f r^2)=∫ r,f r^2 := by
  simp only [normalizedDilation,mul_pow,integral_const_mul]
  rw [euclidean_volume_change_inv (fun r => f r^2) hε,←mul_assoc,
    amplitude_square_times_volume d hε,one_mul]

theorem raw_dilation_coulomb_potential {d : ℕ} (f : Euc d→ℝ) {p ε : ℝ} (hε : 0<ε) :
    (∫ r, ‖r‖^(-p) * normalizedDilation ε f r^2) =
      ε^(-p)*(∫ r,‖r‖^(-p)*f r^2) := by
  have hnorm (r : Euc d) : ‖r‖^(-p) = ε^(-p)*‖ε⁻¹ • r‖^(-p) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hε),Real.mul_rpow (inv_nonneg.mpr hε.le)
      (norm_nonneg _),←mul_assoc,Real.inv_rpow hε.le]
    rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hε _).ne',one_mul]
  have he (r : Euc d) : ‖r‖^(-p)*normalizedDilation ε f r^2 =
      (ε^(-p)*(ε^(-(d:ℝ)/2))^2)*((fun x : Euc d => ‖x‖^(-p)*f x^2) (ε⁻¹ • r)) := by
    rw [hnorm r,normalizedDilation,mul_pow]
    ring
  simp_rw [he]
  rw [integral_const_mul,euclidean_volume_change_inv (fun r => ‖r‖^(-p)*f r^2) hε]
  rw [←mul_assoc,mul_assoc (ε^(-p)),amplitude_square_times_volume d hε, mul_one]

theorem raw_dilation_derivative {d : ℕ} {f : Euc d→ℝ} (hf : Differentiable ℝ f)
    {ε : ℝ} (hε : 0<ε) (r : Euc d) :
    fderiv ℝ (normalizedDilation ε f) r =
      (ε^(-(d:ℝ)/2)*ε⁻¹) • fderiv ℝ f (ε⁻¹ • r) := by
  have hs : HasFDerivAt (fun x : Euc d => ε⁻¹ • x)
      (ε⁻¹ • (ContinuousLinearMap.id ℝ (Euc d))) r :=
    (ε⁻¹ • (ContinuousLinearMap.id ℝ (Euc d))).hasFDerivAt
  have hd := ((hf (ε⁻¹ • r)).hasFDerivAt.comp r hs).fun_const_smul (R:=ℝ) (ε^(-(d:ℝ)/2))
  change fderiv ℝ (fun x : Euc d => (ε^(-(d:ℝ)/2)) • f (ε⁻¹ • x)) r = _
  have hd' : fderiv ℝ (fun x : Euc d => (ε^(-(d:ℝ)/2)) • f (ε⁻¹ • x)) r = _ := hd.fderiv
  rw [hd']
  ext x
  simp [ContinuousLinearMap.comp_apply, mul_assoc]

theorem raw_dilation_kinetic {d : ℕ} {f : Euc d→ℝ} (hf : Differentiable ℝ f) {ε : ℝ} (hε : 0<ε) :
    (∫ r,‖fderiv ℝ (normalizedDilation ε f) r‖^2)=ε⁻¹^2*(∫ r,‖fderiv ℝ f r‖^2) := by
  simp_rw [raw_dilation_derivative hf hε, norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    integral_const_mul]
  rw [euclidean_volume_change_inv (fun r => ‖fderiv ℝ f r‖^2) hε]
  have hm := amplitude_square_times_volume d hε
  linear_combination (ε⁻¹)^2*(∫ r,‖fderiv ℝ f r‖^2)*hm

end MuellerPair
