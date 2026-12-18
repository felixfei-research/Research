import GinibreBulkKernelBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.Matrix

open MeasureTheory Filter Set Real Complex Matrix
open scoped SchwartzMap ENNReal InnerProductSpace ComplexConjugate Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 3500000

lemma bulkFiniteKernel_continuous (n : ℕ) (y₀ a : ℝ) :
    Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      bulkKernelFinite n y₀ a q.1.1 q.1.2 q.2.1 q.2.2) := by
  have hR : Continuous (bulkRawEvaluationVector n y₀) := by
    unfold bulkRawEvaluationVector
    apply continuous_finset_sum
    intro j hj
    exact (((bulkPhysicalSchwartz (bulkN n) (bulkN_pos n) y₀ j).continuous).star.smul continuous_const)
  have hT : Continuous (fun u => bulkFiniteTranslationStar (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) u) := by
    unfold bulkFiniteTranslationStar
    apply NormedSpace.exp_continuous.comp
    fun_prop
  have hE : Continuous (fun q : ℝ × ℝ => bulkFiniteEval n y₀ q.1 q.2) := by
    unfold bulkFiniteEval
    exact (hT.comp continuous_fst).clm_apply (hR.comp continuous_snd)
  have hF : Continuous (bulkFactor n a) := by unfold bulkFactor; fun_prop
  unfold bulkKernelFinite
  exact (Complex.continuous_ofReal.comp ((hF.comp (continuous_fst.comp continuous_fst)).mul
    (hF.comp (continuous_fst.comp continuous_snd)))).mul
    ((hE.comp continuous_fst).inner
      (((Ring.inverse (bulkFiniteGram (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) a)).continuous).comp
        (hE.comp continuous_snd)))

def bulkFredholmTerm (μ : Measure (ℝ × ℝ)) (test : ℝ × ℝ → ℂ)
    (K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ) (k : ℕ) : ℂ :=
  (k.factorial:ℂ)⁻¹ *
    ∫ f : Fin k → ℝ × ℝ, (∏ i, test (f i)) * (Matrix.of (fun i j => K (f i) (f j))).det
      ∂(Measure.pi (fun _ => μ))

def bulkFredholmSeries (μ : Measure (ℝ × ℝ)) (test : ℝ × ℝ → ℂ)
    (K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ) : ℂ :=
  ∑' k : ℕ, bulkFredholmTerm μ test K k

lemma bulkKernelDet_pointwise (k : ℕ) (y₀ a : ℝ) (ha : √2 ≤ a) (hy : y₀^2 < 2)
    (f : Fin k → ℝ × ℝ) :
    Tendsto (fun n => (Matrix.of (fun i j => bulkKernelFinite n y₀ a (f i).1 (f i).2 (f j).1 (f j).2)).det)
      atTop (𝓝 ((Matrix.of (fun i j => bulkPrintedKernel y₀ a (f i).1 (f i).2 (f j).1 (f j).2)).det)) := by
  apply ((continuous_id.matrix_det).tendsto _).comp
  exact tendsto_pi_nhds.2 (fun i => tendsto_pi_nhds.2 (fun j => bulk_actual_Gram_kernel_printed
    y₀ a (f i).1 (f i).2 (f j).1 (f j).2 ha hy))

theorem bulk_actual_Fredholm_series (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (test : ℝ × ℝ → ℂ)
    (ht : Measurable test) (htb : ∀ x, ‖test x‖ ≤ 1) (L y₀ a : ℝ)
    (hμ : ∀ᵐ x ∂μ, |x.1| ≤ L) (ha : √2 ≤ a) (hy : y₀^2 < 2) :
    Tendsto (fun n => bulkFredholmSeries μ test (fun x y => bulkKernelFinite n y₀ a x.1 x.2 y.1 y.2))
      atTop (𝓝 (bulkFredholmSeries μ test (fun x y => bulkPrintedKernel y₀ a x.1 x.2 y.1 y.2))) := by
  let D := (bulkPositiveBound a 2)⁻¹*(3*Real.exp ((|a|+√2)*L))^2
  let m := μ.real univ
  let W := fun k : ℕ => (D*m)^k/(k.factorial:ℝ)
  let F := fun k n (f : Fin k → ℝ × ℝ) =>
    (∏ i, test (f i)) * (Matrix.of (fun i j => bulkKernelFinite n y₀ a (f i).1 (f i).2 (f j).1 (f j).2)).det
  let G := fun k (f : Fin k → ℝ × ℝ) =>
    (∏ i, test (f i)) * (Matrix.of (fun i j => bulkPrintedKernel y₀ a (f i).1 (f i).2 (f j).1 (f j).2)).det
  let μprod := fun k : ℕ => Measure.pi (fun _ : Fin k => μ)
  have hF : ∀ k n, Measurable (F k n) := by
    intro k n
    unfold F
    apply Measurable.mul
    · exact Finset.measurable_prod _ (fun i _ => ht.comp (measurable_pi_apply i))
    · simp only [Matrix.det_apply', Matrix.of_apply]
      apply Finset.measurable_sum
      intro σ _
      apply Measurable.const_mul
      apply Finset.measurable_prod
      intro i _
      have hσ : Measurable (fun f : Fin k → ℝ × ℝ => f (σ i)) := measurable_pi_apply (σ i)
      have hi : Measurable (fun f : Fin k → ℝ × ℝ => f i) := measurable_pi_apply i
      have hp : Measurable (fun f : Fin k → ℝ × ℝ => (f (σ i),f i)) := hσ.prodMk hi
      have hme : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        bulkKernelFinite n y₀ a q.1.1 q.1.2 q.2.1 q.2.2) := (bulkFiniteKernel_continuous n y₀ a).measurable
      intro S hS
      have hh := hp (hme hS)
      exact hh

  have hconv : ∀ k f, Tendsto (fun n => F k n f) atTop (𝓝 (G k f)) :=
    fun k f => (bulkKernelDet_pointwise k y₀ a ha hy f).const_mul _
  have hbox (k : ℕ) : ∀ᵐ f ∂μprod k, ∀ i, |(f i).1| ≤ L := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => μ) i).ae hμ
  have hb (k n : ℕ) : ∀ᵐ f ∂μprod k, ‖F k n f‖ ≤ D^k := by
    filter_upwards [hbox k] with f hf
    have hdet := bulkKernelDet_uniform n k y₀ a L f hf
    have ht₁ : ‖∏ i, test (f i)‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => htb _)
    unfold F
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right ht₁ (norm_nonneg _)).trans (by simpa only [one_mul] using hdet)
  have hI (k : ℕ) : Integrable (fun _ : Fin k → ℝ × ℝ => D^k) (μprod k) := integrable_const _
  have hw : Summable W := (NormedSpace.expSeries_div_hasSum_exp ℝ (D*m)).summable
  unfold bulkFredholmSeries
  apply tendsto_tsum_of_dominated_convergence hw
  · intro k
    have hInt : Tendsto (fun n => ∫ f, F k n f ∂μprod k) atTop (𝓝 (∫ f, G k f ∂μprod k)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => D^k)
      · exact fun n => (hF k n).aestronglyMeasurable
      · exact hI k
      · exact hb k
      · exact Eventually.of_forall (hconv k)
    exact hInt.const_mul (k.factorial:ℂ)⁻¹
  · filter_upwards [] with n k
    change ‖(k.factorial:ℂ)⁻¹*(∫ f, F k n f ∂μprod k)‖ ≤ W k
    have hbound := (norm_integral_le_integral_norm _).trans
      (integral_mono_ae ((hI k).mono' (hF k n).aestronglyMeasurable (hb k n)).norm (hI k) (hb k n))
    have hmass : (μprod k).real univ = m^k := by
      simp [μprod,Measure.real,Measure.pi_univ,m,ENNReal.toReal_pow]
    rw [integral_const,hmass,smul_eq_mul] at hbound
    rw [norm_mul,norm_inv,Complex.norm_natCast]
    unfold W
    rw [mul_pow,div_eq_inv_mul,mul_comm (D^k)]
    exact mul_le_mul_of_nonneg_left hbound (by positivity)

#print axioms bulk_actual_Fredholm_series
end
end GinibreWall
