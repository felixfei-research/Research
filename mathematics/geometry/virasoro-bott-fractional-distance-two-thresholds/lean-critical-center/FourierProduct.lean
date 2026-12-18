import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory AddCircle
noncomputable section
namespace VirasoroCritical

theorem circle_fourier_mul {T : ℝ} [Fact (0 < T)]
    (f g : C(AddCircle T, ℂ)) (hg : Summable (fourierCoeff g)) (k : ℤ) :
    fourierCoeff (f*g : C(AddCircle T,ℂ)) k =
      ∑' l : ℤ, fourierCoeff f (k-l) * fourierCoeff g l := by
  let F := fun (l : ℤ) (x : AddCircle T) =>
    fourier (-(k-l)) x * f x * fourierCoeff g l
  have Fcont (l : ℤ) : Continuous (F l) :=
    (((fourier (-(k-l))).continuous.mul f.continuous).mul continuous_const)
  have FI (l : ℤ) : Integrable (F l) haarAddCircle := (Fcont l).integrable_of_hasCompactSupport ((isClosed_tsupport _).isCompact)
  have Fn (l : ℤ) (x : AddCircle T) :
      ‖F l x‖ = ‖f x‖ * ‖fourierCoeff g l‖ := by
    simp [F, norm_mul, fourier_norm]
  have Fns : Summable fun l : ℤ => ∫ x, ‖F l x‖ ∂haarAddCircle := by
    have he (l : ℤ) : (∫ x, ‖F l x‖ ∂haarAddCircle) =
        (∫ x : AddCircle T, ‖f x‖ ∂haarAddCircle) * ‖fourierCoeff g l‖ := by
      simp_rw [Fn, integral_mul_const]
    simp_rw [he]
    exact hg.norm.mul_left _
  have H := integral_tsum_of_summable_integral_norm FI Fns
  have LP (l : ℤ) : (∫ x, F l x ∂haarAddCircle) =
        fourierCoeff f (k-l) * fourierCoeff g l := by
    dsimp [F]
    rw [integral_mul_const]
    rfl
  have RP (x : AddCircle T) : (∑' l, F l x) =
      fourier (-k) x * (f x * g x) := by
    have eq (l : ℤ) : F l x =
         (fourier (-k) x * f x) * (fourierCoeff g l * fourier l x) := by
      change fourier (-(k-l)) x * f x * fourierCoeff g l = _
      rw [show -(k-l) = -k+l by omega, fourier_add]
      ring
    simp_rw [eq]
    have Hs := has_pointwise_sum_fourier_series_of_summable hg x
    rw [← mul_assoc]
    simp only [smul_eq_mul] at Hs
    exact (Hs.mul_left _).tsum_eq
  rw [fourierCoeff]
  simp_rw [LP, RP] at H
  simpa [smul_eq_mul] using H.symm
#print axioms circle_fourier_mul
end VirasoroCritical

namespace VirasoroCritical
open AddCircle MeasureTheory
noncomputable section
theorem infinite_cs_nonneg {ι : Type*} (f g : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hfs : Summable fun i => f i ^ 2) (hgs : Summable fun i => g i ^ 2) :
    Summable (fun i => f i*g i) ∧
    (∑' i, f i*g i) ≤ Real.sqrt (∑' i, f i^2) * Real.sqrt (∑' i, g i^2) := by
  have hs : Summable (fun i => f i*g i) := by
    apply Summable.of_nonneg_of_le (fun i => mul_nonneg (hf i) (hg i)) _
      ((hfs.add hgs).div_const 2)
    intro i
    dsimp
    nlinarith [sq_nonneg (f i-g i)]
  refine ⟨hs, hs.tsum_le_of_sum_le fun s => ?_⟩
  refine (Real.sum_mul_le_sqrt_mul_sqrt s f g).trans ?_
  apply mul_le_mul
  · exact Real.sqrt_le_sqrt (hfs.sum_le_tsum _ fun i _ => sq_nonneg _)
  · exact Real.sqrt_le_sqrt (hgs.sum_le_tsum _ fun i _ => sq_nonneg _)
  · positivity
  · positivity

theorem actual_pairing_from_coefficients {T : ℝ} [Fact (0 < T)]
    (f g : C(AddCircle T, ℂ)) (hg : Summable (fourierCoeff g)) (x y : ℤ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxs : Summable fun i => x i ^ 2) (hys : Summable fun i => y i ^ 2)
    (hxy : ∀ i, ‖fourierCoeff f (-i) * fourierCoeff g i‖ ≤ x i * y i) :
    ‖∫ a : AddCircle T, f a * g a ∂haarAddCircle‖ ≤
      Real.sqrt (∑' i, x i^2) * Real.sqrt (∑' i, y i^2) := by
  have h0 : fourierCoeff (f*g : C(AddCircle T,ℂ)) 0 =
      ∫ a : AddCircle T, f a * g a ∂haarAddCircle := by simp [fourierCoeff]
  rw [← h0, circle_fourier_mul f g hg 0]
  simp only [zero_sub]
  obtain ⟨hs, hcs⟩ := infinite_cs_nonneg x y hx hy hxs hys
  have hn : Summable (fun i => ‖fourierCoeff f (-i) * fourierCoeff g i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hxy hs
  exact (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hxy hs).trans hcs)
#print axioms actual_pairing_from_coefficients
end
end VirasoroCritical
