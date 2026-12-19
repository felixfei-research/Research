import BBMConvexTree
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Prod
open Set MeasureTheory Filter
open scoped ENNReal NNReal
namespace BBMConvergent

theorem daughter_fractional_jensen (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] {q : ℝ}
    (hq : 0≤q) (h1 : q≤1) (hf : Integrable (fun x : ℝ≥0 => (x:ℝ)) μ) :
    Integrable (fun x : ℝ≥0 => (x:ℝ)^q) μ ∧
    (∫ x : ℝ≥0,(x:ℝ)^q ∂μ) ≤ (∫ x : ℝ≥0,(x:ℝ) ∂μ)^q := by
  have hm : AEStronglyMeasurable (fun x : ℝ≥0 => (x:ℝ)^q) μ :=
    (by fun_prop : Measurable (fun x : ℝ≥0 => (x:ℝ)^q)).aestronglyMeasurable
  have hi : Integrable (fun x : ℝ≥0 => (x:ℝ)^q) μ := by
    apply ((integrable_const (1:ℝ)).add hf).mono' hm
    filter_upwards with x
    change ‖(x:ℝ)^q‖ ≤ 1+(x:ℝ)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (show 0≤(x:ℝ) from x.2) q)]
    by_cases hx : (x:ℝ)≤1
    · have h := Real.rpow_le_rpow x.2 hx hq
      rw [Real.one_rpow] at h
      exact h.trans (le_add_of_nonneg_right (show 0≤(x:ℝ) from x.2))
    · have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) h1
      rw [Real.rpow_one] at h
      linarith
  refine ⟨hi,(Real.concaveOn_rpow hq h1).le_map_integral ?_ isClosed_Ici
    (Eventually.of_forall fun x : ℝ≥0 => x.2) hf hi⟩
  refine continuousOn_id.rpow_const ?_
  exact fun _ _ => Or.inr hq

theorem independent_daughter_increment (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    {p F : ℝ} (hp : 1≤p) (hp2 : p≤2) (hF : 0≤F)
    (hf : Integrable (fun x : ℝ≥0 => (x:ℝ)) μ)
    (hm : (∫ x : ℝ≥0,(x:ℝ) ∂μ) ≤ F) :
    (∫⁻ d : ℝ≥0×ℝ≥0, ENNReal.ofReal (increment p d.1 d.2) ∂μ.prod μ) ≤
      ENNReal.ofReal (8*F^p) := by
  let M := ∫ x : ℝ≥0,(x:ℝ) ∂μ
  have hM0 : 0≤M := integral_nonneg fun x => x.2
  obtain ⟨hq,hJ⟩ := daughter_fractional_jensen μ (show 0≤p-1 by linarith)
    (show p-1≤1 by linarith) hf
  let G := fun d : ℝ≥0×ℝ≥0 => 4*((d.1:ℝ)^(p-1)*(d.2:ℝ)+(d.2:ℝ)^(p-1)*(d.1:ℝ))
  have hgi : Integrable G (μ.prod μ) := by
    have hA := hq.mul_prod hf
    have hB := hf.mul_prod hq
    simpa [G,mul_comm] using (hA.add hB).const_mul (4:ℝ)
  have hmJ : 0≤(∫ x : ℝ≥0,(x:ℝ)^(p-1) ∂μ) :=
    integral_nonneg fun x => Real.rpow_nonneg x.2 _
  have hMp : M^(p-1)*M=M^p := by
    by_cases h : M=0
    · simp [h,Real.zero_rpow (show p≠0 by linarith)]
    have hpos : 0<M := lt_of_le_of_ne hM0 (Ne.symm h)
    conv_rhs => rw [show p=(p-1)+1 by ring,Real.rpow_add hpos,Real.rpow_one]
  refine (lintegral_mono (fun d => ENNReal.ofReal_le_ofReal
    (increment_uniform_upper hp hp2 d.1.2 d.2.2))).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hgi
    (Eventually.of_forall fun d : ℝ≥0×ℝ≥0 => by dsimp [G]; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hInt : ∫ d, G d ∂μ.prod μ =
      8*(∫ x : ℝ≥0,(x:ℝ)^(p-1) ∂μ)*M := by
    unfold G
    rw [integral_const_mul,integral_add (hq.mul_prod hf) (by simpa only [mul_comm] using hf.mul_prod hq)]
    have hE := integral_prod_mul (μ := μ) (ν := μ) (fun x : ℝ≥0 => (x:ℝ)^(p-1)) (fun x : ℝ≥0 => (x:ℝ))
    rw [hE]
    have he : (∫ d : ℝ≥0×ℝ≥0, (d.2:ℝ)^(p-1)*(d.1:ℝ) ∂μ.prod μ) =
        M*(∫ x : ℝ≥0,(x:ℝ)^(p-1) ∂μ) := by
      simpa only [mul_comm] using (integral_prod_mul (μ := μ) (ν := μ)
        (fun x : ℝ≥0 => (x:ℝ)) (fun x : ℝ≥0 => (x:ℝ)^(p-1)))
    rw [he]
    dsimp [M]
    ring
  rw [hInt]
  calc
    _ ≤ 8*(M^(p-1)*M) := by
      have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ hM0) (by norm_num : (0:ℝ)≤8)
      simpa only [mul_assoc] using hh
    _ = _ := by rw [hMp]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM0 hm (by linarith)) (by norm_num)

end BBMConvergent
