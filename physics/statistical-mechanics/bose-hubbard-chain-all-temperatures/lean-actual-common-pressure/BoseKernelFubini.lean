import BoseLinearHistoryChain
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Real InnerProductSpace
noncomputable section
namespace BoseTransfer
open Classical

variable {A : Type*} [MeasurableSpace A] (m : Measure A) [SigmaFinite m]

theorem kernel_tensor_product_integrable (K : HistL2 (m.prod m)) (f g : HistL2 m) :
    Integrable (fun z : A×A => K z*f z.2*g z.1) (m.prod m) := by
  have hI := L2.integrable_inner (𝕜:=ℝ) K (historyTensor m f g)
  apply hI.congr
  filter_upwards [historyTensor_ae m f g] with z hz
  change (historyTensor m f g) z * K z = K z*f z.2*g z.1
  rw [hz]
  ring

theorem actualKernelTransfer_ae_integral (K : HistL2 (m.prod m)) (f : HistL2 m) :
    (actualKernelTransfer m K f : A → ℝ) =ᵐ[m] fun a => ∫ b, K (a,b)*f b ∂m := by
  let u := actualKernelTransfer m K f
  let F := fun a => ∫ b, K (a,b)*f b ∂m
  have htest (s : Set A) (hs : MeasurableSet s) (hm : m s < ∞) :
      IntegrableOn F s m ∧ (∫ a in s, u a ∂m) = ∫ a in s, F a ∂m := by
    let g : HistL2 m := indicatorConstLp 2 hs hm.ne (1:ℝ)
    let oneS : A → ℝ := s.indicator (fun _ => 1)
    have hg : (g : A → ℝ) =ᵐ[m] oneS := indicatorConstLp_coeFn
    let P : A×A → ℝ := fun z => K z*f z.2*g z.1
    have hI : Integrable P (m.prod m) := kernel_tensor_product_integrable m K f g
    let D := fun a => ∫ b, P (a,b) ∂m
    have hD : Integrable D m := hI.integral_prod_left
    have he : D =ᵐ[m] s.indicator F := by
      filter_upwards [hg] with a ha
      unfold D P F
      change (∫ b, (K (a,b)*f b)*g a ∂m) = _
      rw [integral_mul_const,ha]
      by_cases ha' : a ∈ s <;> simp [oneS,ha']
    refine ⟨(integrable_indicator_iff hs).mp (hD.congr he),?_⟩
    calc
      _ = ⟪u,g⟫_ℝ := by
        rw [L2.inner_def,← integral_indicator hs]
        apply integral_congr_ae
        filter_upwards [hg] with a ha
        change s.indicator (fun x => u x) a = g a * u a
        rw [ha]
        by_cases ha' : a ∈ s <;> simp [oneS,ha']
      _ = ∫ z, P z ∂(m.prod m) := actualKernelTransfer_pair m K f g
      _ = ∫ a, D a ∂m := integral_prod P hI
      _ = ∫ a in s, F a ∂m := by rw [← integral_indicator hs]; exact integral_congr_ae he
  exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s hs hm => by
      letI : IsFiniteMeasure (m.restrict s) := ⟨by rw [Measure.restrict_apply_univ]; exact hm⟩
      exact ((Lp.memLp u).restrict s).integrable (by norm_num))
    (fun s hs hm => (htest s hs hm).1) (fun s hs hm => (htest s hs hm).2)

theorem actualKernelTransfer_positive_formula (K : HistL2 (m.prod m)) (f : HistL2 m)
    (k : A×A → ℝ) (hk : Measurable k) (hKr : k =ᵐ[m.prod m] K)
    (hn : ∀ z, 0 ≤ k z) (hf : ∀ᵐ a ∂m, 0 ≤ f a) :
    ∀ᵐ a ∂m, 0 ≤ actualKernelTransfer m K f a ∧
      ENNReal.ofReal (actualKernelTransfer m K f a) =
        ∫⁻ b, ENNReal.ofReal (k (a,b)) * ENNReal.ofReal (f b) ∂m := by
  have hsq : Integrable (fun z => k z ^ 2) (m.prod m) := by
    apply (L2.integrable_inner (𝕜:=ℝ) K K).congr
    filter_upwards [hKr] with z hz
    change K z * K z = k z^2
    rw [hz,pow_two]
  have hrows := hsq.prod_right_ae
  filter_upwards [actualKernelTransfer_ae_integral m K f, Measure.ae_ae_of_ae_prod hKr,hrows] with a ha hKr' hr
  have hk' : AEStronglyMeasurable (fun b => k (a,b)) m :=
    (hk.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hrow : MemLp (fun b => k (a,b)) 2 m := by
    apply (integrable_norm_rpow_iff hk' (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp)).mp
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hn _),ENNReal.toReal_ofNat,Real.rpow_ofNat] using hr
  have hp : Integrable (fun b => k (a,b)*f b) m := by
    apply memLp_one_iff_integrable.mp
    exact MemLp.mul (Lp.memLp f) hrow
  have ha' : actualKernelTransfer m K f a = ∫ b, k (a,b)*f b ∂m := by
    refine ha.trans (integral_congr_ae ?_)
    filter_upwards [hKr'] with b hb
    rw [hb]
  have hmn : ∀ᵐ b ∂m, 0 ≤ k (a,b)*f b := by
    filter_upwards [hf] with b hb
    exact mul_nonneg (hn _) hb
  refine ⟨ha' ▸ ?_,?_⟩
  · exact integral_nonneg_of_ae hmn
  · rw [ha',ofReal_integral_eq_lintegral_ofReal hp hmn]
    exact lintegral_congr fun b => ENNReal.ofReal_mul (hn _)

#print axioms actualKernelTransfer_positive_formula
#print axioms actualKernelTransfer_ae_integral
end BoseTransfer
