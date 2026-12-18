import GinibreEdgeDetBound
import Mathlib.Topology.Instances.Matrix

open MeasureTheory Filter Set Real Complex Matrix
open scoped ENNReal Topology Real Matrix
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 3500000

lemma edgeKernelFinite_continuous (n : ℕ) (a : ℝ) (ha : √2 < a) :
    Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => edgePhysicalK n a q.1 q.2) := by
  have h : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      ((q.1.1, edgeScale n * q.1.2),(q.2.1,edgeScale n * q.2.2))) := by fun_prop
  unfold edgePhysicalK
  simp_rw [edgeKernel_actual_scaled n a _ _ _ _ ha]
  exact continuous_const.mul ((bulkFiniteKernel_continuous n (Real.sqrt 2) a).comp h)

lemma edgeKernelDet_pointwise (P : BulkEnd) (K : ℝ → ℝ → ℂ) (H : EdgeHermiteInput P K)
    (k : ℕ) (a : ℝ) (ha : √2 < a) (f : Fin k → ℝ × ℝ) :
    Tendsto (fun n => (Matrix.of (fun i j => edgePhysicalK n a (f i) (f j))).det)
      atTop (𝓝 ((Matrix.of (fun i j => edgeMarkedKernel K a (f i).1 (f i).2 (f j).1 (f j).2)).det)) := by
  apply ((continuous_id.matrix_det).tendsto _).comp
  exact tendsto_pi_nhds.2 (fun i => tendsto_pi_nhds.2 (fun j => edge_actual_marked_kernel_pointwise
    P K H a (f i).1 (f i).2 (f j).1 (f j).2 ha))

theorem edge_actual_Fredholm_series (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (test : ℝ × ℝ → ℂ)
    (ht : Measurable test) (htb : ∀ x, ‖test x‖ ≤ 1) (P : BulkEnd) (K : ℝ → ℝ → ℂ)
    (H : EdgeHermiteInput P K) (L a : ℝ) (V : Set ℝ) (hV : IsCompact V)
    (hμ : ∀ᵐ x ∂μ, |x.1| ≤ L ∧ x.2 ∈ V) (ha : √2 < a) :
    Tendsto (fun n => bulkFredholmSeries μ test (edgePhysicalK n a))
      atTop (𝓝 (bulkFredholmSeries μ test (fun x y => edgeMarkedKernel K a x.1 x.2 y.1 y.2))) := by
  obtain ⟨M,hM,hMv⟩ := edgeRawEval_uniformOn_compact P K H V hV
  let D := (bulkPositiveBound a 2)⁻¹*(M*Real.exp ((|a|+√2)*L))^2
  let m := μ.real univ
  let W := fun k : ℕ => (D*m)^k/(k.factorial:ℝ)
  let F := fun k n (f : Fin k → ℝ × ℝ) =>
    (∏ i, test (f i)) * (Matrix.of (fun i j => edgePhysicalK n a (f i) (f j))).det
  let G := fun k (f : Fin k → ℝ × ℝ) =>
    (∏ i, test (f i)) * (Matrix.of (fun i j => edgeMarkedKernel K a (f i).1 (f i).2 (f j).1 (f j).2)).det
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
        edgePhysicalK n a q.1 q.2) := (edgeKernelFinite_continuous n a ha).measurable
      intro S hS
      have hh := hp (hme hS)
      exact hh

  have hconv : ∀ k f, Tendsto (fun n => F k n f) atTop (𝓝 (G k f)) :=
    fun k f => (edgeKernelDet_pointwise P K H k a ha f).const_mul _
  have hbox (k : ℕ) : ∀ᵐ f ∂μprod k, ∀ i, |(f i).1| ≤ L ∧ (f i).2 ∈ V := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => μ) i).ae hμ
  have hb (k n : ℕ) : ∀ᵐ f ∂μprod k, ‖F k n f‖ ≤ D^k := by
    filter_upwards [hbox k] with f hf
    have hdet := edgeKernelDet_bound n k a L M ha hM f (fun i => (hf i).1) (fun i => hMv n (f i).2 (hf i).2)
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


#print axioms edge_actual_Fredholm_series
end
end GinibreWall
