import XuCovarianceRows
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace XuLargeN

theorem real_eigenvalue_abs_le_row_sum {m : ℕ} {A : Fin m → Fin m → ℝ} {L lv : ℝ}
    (hA : ∀ i, (∑ j, |A i j|) ≤ L) {v : Fin m → ℝ}
    (hv : ∃ i, v i ≠ 0)
    (he : ∀ i, ∑ j, A i j*v j = lv*v i) : |lv| ≤ L := by
  obtain ⟨i0,hi0⟩ := hv
  obtain ⟨i,hi,his⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
    (fun i => |v i|) ⟨i0,Finset.mem_univ _⟩
  have hpos : 0 < |v i| := (abs_pos.mpr hi0).trans_le (his i0 (Finset.mem_univ _))
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = |∑ j, A i j*v j| := by rw [he,abs_mul]
    _ ≤ ∑ j, |A i j*v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * |v i| := Finset.sum_le_sum (fun j hj => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (his j hj) (abs_nonneg _))
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hA i) hpos.le

theorem covariance_log_bound {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) :
    -Real.log (1-x) ≤ 2*x := by
  have hp : 0 < 1-x := by linarith [hx.2]
  rw [← Real.log_inv]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  apply h.trans
  rw [← one_div, sub_le_iff_le_add]
  apply (div_le_iff₀ hp).mpr
  nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]

theorem finite_covariance_mgf_bound {m : ℕ} (spec : Fin m → ℝ) {δ : ℝ}
    (hd : 0 < δ) (hnn : ∀ i, 0 ≤ spec i) (hmax : ∀ i, spec i ≤ 6/δ)
    (htrace : ∑ i, spec i ≤ m) :
    Real.exp (-(1/2:ℝ)*∑ i, Real.log (1-2*(δ/24)*spec i))
      ≤ Real.exp ((δ/12)*m) := by
  apply Real.exp_le_exp.mpr
  have hx (i : Fin m) :
      2*(δ/24)*spec i ∈ Icc (0:ℝ) (1/2) := by
    refine ⟨mul_nonneg (by positivity) (hnn i), ?_⟩
    have h := mul_le_mul_of_nonneg_left (hmax i) (show 0 ≤ δ by positivity)
    rw [mul_div_cancel₀ _ hd.ne'] at h
    linarith
  calc
    _ = ∑ i, -(Real.log (1-2*(δ/24)*spec i))/2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intros; ring
    _ ≤ ∑ i, (δ/12)*spec i := Finset.sum_le_sum (fun i _ => by
      linarith [covariance_log_bound (hx i)])
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left htrace (by positivity)

theorem quadratic_escape_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Q : Ω → ℝ) (hQ : Measurable Q)
    (a z C : ℝ) (ha : 0 < a)
    (hmoment : (∫⁻ ω, ENNReal.ofReal (Real.exp (a*Q ω)) ∂μ)
        ≤ ENNReal.ofReal (Real.exp C)) :
    μ {ω | z ≤ Q ω} ≤ ENNReal.ofReal (Real.exp (C-a*z)) := by
  have hf : Measurable (fun ω => ENNReal.ofReal (Real.exp (a*Q ω))) :=
    (Real.measurable_exp.comp (measurable_const.mul hQ)).ennreal_ofReal
  have hc : {ω | z ≤ Q ω} =
      {ω | ENNReal.ofReal (Real.exp (a*z)) ≤ ENNReal.ofReal (Real.exp (a*Q ω))} := by
    ext ω
    simp only [mem_setOf_eq, ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _),Real.exp_le_exp]
    exact (mul_le_mul_iff_right₀ ha).symm
  have h := (mul_meas_ge_le_lintegral hf (ENNReal.ofReal (Real.exp (a*z)))).trans hmoment
  rw [← hc] at h
  have hpos : ENNReal.ofReal (Real.exp (a*z)) ≠ 0 := by positivity
  have hfin : ENNReal.ofReal (Real.exp (a*z)) ≠ ∞ := ENNReal.ofReal_ne_top
  have he : ENNReal.ofReal (Real.exp (a*z)) *
      ENNReal.ofReal (Real.exp (C-a*z)) = ENNReal.ofReal (Real.exp C) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2; ring
  rw [← he] at h
  exact (ENNReal.mul_le_mul_left hpos hfin).1 h


theorem physical_sample_mgf_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {m : ℕ} (X : Ω → Fin m → ℝ) (spec : Fin m → ℝ)
    {δ : ℝ} (hd : δ ∈ Ioc (0:ℝ) 1)
    (hs : ∀ i, 0 ≤ spec i)
    (htrace : ∑ i, spec i = ∑ i : Fin m, sampledCovariance ((i:ℕ)*δ) (i*δ))
    (hev : ∀ i, ∃ v : Fin m → ℝ, (∃ j, v j ≠ 0) ∧
      ∀ j : Fin m, ∑ k : Fin m, sampledCovariance ((j:ℕ)*δ) (k*δ)*v k = spec i*v j)
    (hGaussian : (∫⁻ ω, ENNReal.ofReal (Real.exp ((δ/24)*∑ j, (X ω j)^2)) ∂μ) =
      ENNReal.ofReal (Real.exp (-(1/2:ℝ)*∑ i, Real.log (1-2*(δ/24)*spec i)))) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp ((δ/24)*∑ j, (X ω j)^2)) ∂μ) ≤
      ENNReal.ofReal (Real.exp ((δ/12)*m)) := by
  rw [hGaussian]
  apply ENNReal.ofReal_le_ofReal
  apply finite_covariance_mgf_bound spec hd.1 hs
  · intro i
    obtain ⟨v,hv,hvA⟩ := hev i
    have h := real_eigenvalue_abs_le_row_sum
      (A := fun j k : Fin m => sampledCovariance ((j:ℕ)*δ) (k*δ))
      (L := 6/δ) (lv := spec i) (fun j => ?_) hv hvA
    · simpa [abs_of_nonneg (hs i)] using h
    · rw [Fin.sum_univ_eq_sum_range (fun k => |sampledCovariance ((j:ℕ)*δ) (k*δ)|)]
      exact geometric_covariance_row hd j.isLt
  · rw [htrace]
    calc
      _ ≤ ∑ _i : Fin m, (1:ℝ) := Finset.sum_le_sum (fun i _ => by
        have h0 : 0 ≤ (i:ℕ)*δ := mul_nonneg (Nat.cast_nonneg _) hd.1.le
        simpa using (sampledCovariance_interval h0 (le_refl _)).2)
      _ = _ := by simp

end XuLargeN
