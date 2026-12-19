import BoseTransferFinal
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Set Filter
open scoped ENNReal Topology Real InnerProductSpace
namespace BoseTransfer
noncomputable section
set_option maxHeartbeats 4200000

section Generic
variable {A : Type*} [MeasurableSpace A] (m : Measure A) [SFinite m]

lemma tensorSquareMemLp
    (f g : A → ℝ) (hf : MemLp f 2 m) (hg : MemLp g 2 m) :
    MemLp (fun z : A × A => f z.2*g z.1) 2 (m.prod m) := by
  have hf' := hf.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := m) (ν := m))
  have hg' := hg.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := m) (ν := m))
  refine ⟨hf'.mul hg',?_⟩
  have he (k : A → ℝ) :
      eLpNorm k 2 m = (∫⁻ a, ‖k a‖ₑ ^ (2:ℝ) ∂m) ^ ((2:ℝ)⁻¹) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp)]
    norm_num
  have he' : (∫⁻ z : A×A, ‖f z.2*g z.1‖ₑ ^ (2:ℝ) ∂(m.prod m)) =
    (∫⁻ a, ‖g a‖ₑ ^ (2:ℝ) ∂m) * (∫⁻ b, ‖f b‖ₑ ^ (2:ℝ) ∂m) := by
    simp_rw [enorm_mul,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),mul_comm (‖f _‖ₑ ^ (2:ℝ))]
    exact lintegral_prod_mul (hg.1.aemeasurable.enorm.pow_const _) (hf.1.aemeasurable.enorm.pow_const _)
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat,one_div]
  rw [he',ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← he f,← he g]
  exact ENNReal.mul_lt_top hg.eLpNorm_lt_top hf.eLpNorm_lt_top

abbrev HistL2 (m : Measure A) := Lp ℝ 2 m

def historyTensor (f g : HistL2 m) : HistL2 (m.prod m) :=
  (tensorSquareMemLp m f g (Lp.memLp f) (Lp.memLp g)).toLp _

lemma historyTensor_ae (f g : HistL2 m) :
    historyTensor m f g =ᵐ[m.prod m] (fun z => f z.2*g z.1) :=
  MemLp.coeFn_toLp _

lemma historyTensor_norm (f g : HistL2 m) :
    ‖historyTensor m f g‖ = ‖f‖ * ‖g‖ := by
  have he (k : A → ℝ) : eLpNorm k 2 m = (∫⁻ a, ‖k a‖ₑ ^ (2:ℝ) ∂m) ^ ((2:ℝ)⁻¹) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp)]
    norm_num
  have he' : (∫⁻ z : A×A, ‖f z.2*g z.1‖ₑ ^ (2:ℝ) ∂(m.prod m)) =
    (∫⁻ a, ‖g a‖ₑ ^ (2:ℝ) ∂m) * (∫⁻ b, ‖f b‖ₑ ^ (2:ℝ) ∂m) := by
    simp_rw [enorm_mul,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),mul_comm (‖f _‖ₑ ^ (2:ℝ))]
    exact lintegral_prod_mul ((Lp.memLp g).1.aemeasurable.enorm.pow_const _)
      ((Lp.memLp f).1.aemeasurable.enorm.pow_const _)
  unfold historyTensor
  rw [Lp.norm_toLp,eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat,one_div]
  rw [he',ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← he f,← he g,ENNReal.toReal_mul,
    ← Lp.norm_def,← Lp.norm_def,mul_comm]

private lemma historyTensor_add_left (f h g : HistL2 m) :
    historyTensor m (f+h) g = historyTensor m f g + historyTensor m h g := by
  apply Lp.ext
  filter_upwards [historyTensor_ae m (f+h) g, historyTensor_ae m f g, historyTensor_ae m h g,
    Lp.coeFn_add (historyTensor m f g) (historyTensor m h g),
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add f h)] with z h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h4 h5
  exact h1.trans (by rw [h4,h2,h3,h5,add_mul])

private lemma historyTensor_add_right (f g h : HistL2 m) :
    historyTensor m f (g+h) = historyTensor m f g + historyTensor m f h := by
  apply Lp.ext
  filter_upwards [historyTensor_ae m f (g+h), historyTensor_ae m f g, historyTensor_ae m f h,
    Lp.coeFn_add (historyTensor m f g) (historyTensor m f h),
    Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add g h)] with z h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h4 h5
  exact h1.trans (by rw [h4,h2,h3,h5,mul_add])

private lemma historyTensor_smul_left (r : ℝ) (f g : HistL2 m) :
    historyTensor m (r • f) g = r • historyTensor m f g := by
  apply Lp.ext
  filter_upwards [historyTensor_ae m (r • f) g, historyTensor_ae m f g,
    Lp.coeFn_smul r (historyTensor m f g),
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul r f)] with z h1 h2 h3 h4
  simp only [Pi.smul_apply] at h3 h4
  exact h1.trans (by rw [h3,h2,h4]; simp [smul_eq_mul,mul_assoc])

private lemma historyTensor_smul_right (r : ℝ) (f g : HistL2 m) :
    historyTensor m f (r • g) = r • historyTensor m f g := by
  apply Lp.ext
  filter_upwards [historyTensor_ae m f (r • g), historyTensor_ae m f g,
    Lp.coeFn_smul r (historyTensor m f g),
    Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul r g)] with z h1 h2 h3 h4
  simp only [Pi.smul_apply] at h3 h4
  exact h1.trans (by rw [h3,h2,h4]; simp [smul_eq_mul]; ring)

def actualKernelForm (K : HistL2 (m.prod m)) : HistL2 m →L[ℝ] HistL2 m →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun f g => ⟪K,historyTensor m f g⟫_ℝ)
    (fun f h g => by simp only [historyTensor_add_left,inner_add_right])
    (fun r f g => by simp only [historyTensor_smul_left,real_inner_smul_right,smul_eq_mul])
    (fun f g h => by simp only [historyTensor_add_right,inner_add_right])
    (fun r f g => by simp only [historyTensor_smul_right,real_inner_smul_right,smul_eq_mul])).mkContinuous₂
      ‖K‖ (fun f g => by
        change ‖⟪K,historyTensor m f g⟫_ℝ‖ ≤ ‖K‖*‖f‖*‖g‖
        simpa only [historyTensor_norm,mul_assoc] using norm_inner_le_norm K (historyTensor m f g))

def actualKernelTransfer (K : HistL2 (m.prod m)) : HistL2 m →L[ℝ] HistL2 m :=
  InnerProductSpace.continuousLinearMapOfBilin (actualKernelForm m K)

theorem actualKernelTransfer_pair (K : HistL2 (m.prod m)) (f g : HistL2 m) :
    ⟪actualKernelTransfer m K f,g⟫_ℝ = ∫ z : A×A, K z*f z.2*g z.1 ∂(m.prod m) := by
  rw [actualKernelTransfer,InnerProductSpace.continuousLinearMapOfBilin_apply]
  change ⟪K,historyTensor m f g⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [historyTensor_ae m f g] with z hz
  rw [hz]
  change (f z.2*g z.1) * K z = K z*f z.2*g z.1
  ring

theorem actualKernelTransfer_pair_inner (K : HistL2 (m.prod m)) (f g : HistL2 m) :
    ⟪actualKernelTransfer m K f,g⟫_ℝ = ⟪K, historyTensor m f g⟫_ℝ := by
  rw [actualKernelTransfer, InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

theorem actualKernelTransfer_opNorm (K : HistL2 (m.prod m)) :
    ‖actualKernelTransfer m K‖ ≤ ‖K‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  let v := actualKernelTransfer m K f
  by_cases hv : ‖v‖ = 0
  · show ‖v‖ ≤ _
    rw [hv]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h := norm_inner_le_norm (𝕜 := ℝ) K (historyTensor m f v)
  rw [← actualKernelTransfer_pair_inner,real_inner_self_eq_norm_mul_norm,historyTensor_norm,
    Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg v)),← mul_assoc] at h
  change ‖v‖*‖v‖ ≤ (‖K‖*‖f‖)*‖v‖ at h
  exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv))).mp h

theorem actualKernelTransfer_sub (K L : HistL2 (m.prod m)) :
    actualKernelTransfer m (K-L) = actualKernelTransfer m K - actualKernelTransfer m L := by
  ext f : 1
  apply ext_inner_right (𝕜 := ℝ)
  intro g
  rw [ContinuousLinearMap.sub_apply,inner_sub_left]
  repeat rw [actualKernelTransfer_pair_inner]
  rw [inner_sub_left]

theorem actualKernelTransfer_dist (K L : HistL2 (m.prod m)) :
    dist (actualKernelTransfer m K) (actualKernelTransfer m L) ≤ dist K L := by
  simpa only [dist_eq_norm,actualKernelTransfer_sub] using actualKernelTransfer_opNorm m (K-L)

end Generic
instance bondMeasure_sFinite : SFinite bondMeasure := by
  unfold bondMeasure
  letI (s : MarkShape) : IsFiniteMeasure
      ((volume : Measure (Times s.1)).restrict (timeSimplex s.1 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (fin_set_volume_bound s.1 zero_le_one).trans_lt (by simp)⟩
  infer_instance

def boseActualKernelL2 (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) :
    HistL2 historyProduct :=
  (real_kernel_memLp (μ := μ) hβ hU hJ).toLp (realHistoryKernel β U μ J)

def boseActualTransfer (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) :
    HistL2 bondMeasure →L[ℝ] HistL2 bondMeasure :=
  actualKernelTransfer bondMeasure (boseActualKernelL2 β U μ J hβ hU hJ)

theorem boseActualTransfer_pair (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J)
    (f g : HistL2 bondMeasure) :
    ⟪boseActualTransfer β U μ J hβ hU hJ f,g⟫_ℝ =
      ∫ z : BondHistory×BondHistory, realHistoryKernel β U μ J z*f z.2*g z.1 ∂historyProduct := by
  rw [boseActualTransfer,actualKernelTransfer_pair]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (real_kernel_memLp (μ := μ) hβ hU hJ)] with z hz
  change boseActualKernelL2 β U μ J hβ hU hJ z = _ at hz
  rw [hz]

lemma cutoffHistoryKernelMemLp (Q : ℕ) (β U μ J : ℝ)
    (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) :
    MemLp (fun x : BondHistory×BondHistory => bondKernel Q β U μ J x.1 x.2) 2 historyProduct := by
  apply (real_kernel_memLp (μ := μ) hβ hU hJ).of_le_mul (c := 1)
    (physical_kernel_aemeasurable Q β U μ J).aestronglyMeasurable
  filter_upwards [infiniteKernel_finite_ae (μ := μ) hβ hU hJ] with x hfin
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (bondKernel_nn ..),
    abs_of_nonneg (show 0 ≤ realHistoryKernel β U μ J x from ENNReal.toReal_nonneg)]
  change _ ≤ (infiniteBondKernel β U μ J x.1 x.2).toReal
  rw [← ENNReal.toReal_ofReal (bondKernel_nn Q β U μ J x.1 x.2)]
  exact ENNReal.toReal_mono hfin (le_iSup (fun R => ENNReal.ofReal (bondKernel R β U μ J x.1 x.2)) Q)

def cutoffBoseKernelL2 (Q : ℕ) (β U μ J : ℝ)
    (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) : HistL2 historyProduct :=
  (cutoffHistoryKernelMemLp Q β U μ J hβ hU hJ).toLp _

theorem boseActualTransfer_cutoff_tendsto (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) :
    Tendsto (fun Q => actualKernelTransfer bondMeasure (cutoffBoseKernelL2 Q β U μ J hβ hU hJ)) atTop
      (𝓝 (boseActualTransfer β U μ J hβ hU hJ)) := by
  let k := boseActualKernelL2 β U μ J hβ hU hJ
  let kq (Q : ℕ) := cutoffBoseKernelL2 Q β U μ J hβ hU hJ
  have hs (Q : ℕ) :
    dist (kq Q) k ^ 2 = ∫ x, (bondKernel Q β U μ J x.1 x.2-realHistoryKernel β U μ J x)^2 ∂historyProduct := by
    rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (kq Q) k,
      MemLp.coeFn_toLp (cutoffHistoryKernelMemLp Q β U μ J hβ hU hJ),
      MemLp.coeFn_toLp (real_kernel_memLp (μ := μ) hβ hU hJ)] with x ha hb hc
    change (kq Q-k) x = kq Q x-k x at ha
    change kq Q x = _ at hb
    change k x = _ at hc
    rw [ha,hb,hc,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have ht := cutoff_l2_squared_tends_zero (μ := μ) hβ hU hJ
  simp_rw [← hs] at ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually_lt_const (show 0<ε^2 by positivity)] with Q hQ
  exact (actualKernelTransfer_dist bondMeasure (kq Q) k).trans_lt
    (lt_of_not_ge (fun he => (not_le_of_gt hQ) (by
      change ε^2 ≤ dist (kq Q) k ^ 2
      gcongr)))

#print axioms boseActualTransfer_pair

end
end BoseTransfer
