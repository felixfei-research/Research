import LLLLandauKernelMean
import LLLLandauGraphInjective
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology ENNReal
set_option maxHeartbeats 800000

def landauWeightedTest (a : ℝ) (k : ℤ) (g : ℝ→ℝ) (p : ℝ × ℝ) : ℂ :=
  (g p.1:ℂ)*(landauIF a k p.1:ℂ)*landauCharacter a k p.2

theorem landau_weighted_test_cont {g : ℝ→ℝ} (hg : Continuous g) (a : ℝ) (k : ℤ) :
    Continuous (landauWeightedTest a k g) := by
  unfold landauWeightedTest landauIF
  exact ((Complex.ofRealCLM.continuous.comp (hg.comp continuous_fst)).mul
    (Complex.ofRealCLM.continuous.comp (by fun_prop))).mul ((landau_character_cont a k).comp continuous_snd)

theorem landau_weighted_pair_integral {L a : ℝ} (k : ℤ) (u : LandauL2 L)
    {g : ℝ→ℝ} (hg : Continuous g) :
    landauPair (landauWeightedTest a k g) u =
      ∫ x, g x • landauWeightedCoeff L a k u x ∂landauLineMeasure L := by
  have hT := landau_weighted_test_cont hg a k
  rw [landau_pair_integral hT]
  have hI : Integrable (fun p=>landauWeightedTest a k g p*u p) (landauSquareMeasure L) :=
    (landau_square_memLp hT L).integrable_mul (Lp.memLp u)
  unfold landauSquareMeasure at hI ⊢
  rw [integral_prod _ hI]
  congr 1
  funext x
  simp only [landauWeightedTest,landauWeightedCoeff,landauCoeff,Complex.real_smul,mul_assoc,← integral_const_mul]

theorem landau_weighted_actual_integrable {L a : ℝ} (k : ℤ) (u : LandauL2 L) :
    Integrable (landauWeightedCoeff L a k u) (landauLineMeasure L) := by
  have hT := landau_weighted_test_cont (g:=fun _=>1) continuous_const a k
  have hI := (landau_square_memLp hT L).integrable_mul (Lp.memLp u)
  have hJ := hI.integral_prod_left
  have E : (fun x => ∫ y, (landauWeightedTest a k (fun _=>1) * (fun p=>u p)) (x,y) ∂landauLineMeasure L) =
      landauWeightedCoeff L a k u := by
    funext x
    simp only [Pi.mul_apply,landauWeightedTest,Complex.ofReal_one,one_mul,landauWeightedCoeff,landauCoeff,mul_assoc,← integral_const_mul]
  exact E ▸ hJ

theorem landau_weighted_pair_smooth {L a : ℝ} (k : ℤ) {f : ℝ × ℝ → ℂ} (hf : Continuous f)
    {g : ℝ→ℝ} (hg : Continuous g) :
    landauPair (landauWeightedTest a k g) (landauToLp L f) =
      ∫ x, g x • landauWeightedCoeff L a k f x ∂landauLineMeasure L := by
  have hT := landau_weighted_test_cont hg a k
  rw [landau_pair_actual hf hT]
  have hI := landau_square_integrable (hT.mul hf) L
  unfold landauSquareMeasure at hI ⊢
  rw [integral_prod _ hI]
  congr 1
  funext x
  simp only [landauWeightedTest,landauWeightedCoeff,landauCoeff,Complex.real_smul,mul_assoc,← integral_const_mul]

theorem landau_uniform_weighted_integrals {L : ℝ} {v : ℕ→ℝ→ℂ} {c : ℂ}
    {g : ℝ→ℝ} (hg : Continuous g)
    (hvi : ∀ n, Integrable (fun x=>g x • v n x) (landauLineMeasure L))
    (hU : ∀ ε>0, ∀ᶠ n in atTop, ∀ x∈Icc 0 L, ‖v n x-c‖<ε) :
    Tendsto (fun n=>∫ x,g x • v n x ∂landauLineMeasure L) atTop
      (𝓝 (∫ x,g x • c ∂landauLineMeasure L)) := by
  have hgi : Integrable g (landauLineMeasure L) := hg.integrableOn_Ioc
  let B := ∫ x,‖g x‖ ∂landauLineMeasure L
  have hB : 0≤B := integral_nonneg fun _=>norm_nonneg _
  have hcI : Integrable (fun x=>g x • c) (landauLineMeasure L) := hgi.smul_const c
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hpos : 0<ε/(B+1) := div_pos hε (by linarith)
  filter_upwards [hU _ hpos] with n hn
  rw [dist_eq_norm,← integral_sub (hvi n) hcI]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  have H : (∫ x, ‖g x • v n x-g x • c‖ ∂landauLineMeasure L) ≤
      ∫ x, (ε/(B+1))*‖g x‖ ∂landauLineMeasure L := by
    apply integral_mono_ae ((hvi n).sub hcI).norm (hgi.norm.const_mul _)
    unfold landauLineMeasure
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp only [Pi.sub_apply]
    rw [← smul_sub,norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hn x (Ioc_subset_Icc_self hx)).le (norm_nonneg _)
  refine H.trans_lt ?_
  rw [integral_const_mul]
  change ε/(B+1)*B < ε
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by linarith : 0<B+1)).2
  nlinarith
theorem landau_weighted_tested_integrable {L a : ℝ} (k : ℤ)
    {f : ℝ × ℝ → ℂ} (hf : Continuous f) {g : ℝ→ℝ} (hg : Continuous g) :
    Integrable (fun x=>g x • landauWeightedCoeff L a k f x) (landauLineMeasure L) := by
  have hT := landau_weighted_test_cont hg a k
  have hI := landau_square_integrable (hT.mul hf) L
  have hJ := hI.integral_prod_left
  have E : (fun x => ∫ y, landauWeightedTest a k g (x,y)*f (x,y) ∂landauLineMeasure L) =
      fun x=>g x • landauWeightedCoeff L a k f x := by
    funext x
    simp only [landauWeightedTest,landauWeightedCoeff,landauCoeff,Complex.real_smul,mul_assoc,← integral_const_mul]
  exact E ▸ hJ

theorem landau_kernel_weighted_coeff_actual {L a : ℝ} (hL : 0<L) (hd : a*L=2*Real.pi)
    {z : LandauAmbient L} (hz : z∈landauH1 L) (hzero : landauGraphFirst z=0) (k : ℤ) :
    landauWeightedCoeff L a k z.1 =ᵐ[landauLineMeasure L]
      fun _=>landauWeightedMean a k z.1 := by
  obtain ⟨f,hf,hconv⟩ := landau_kernel_approximants hz
  have hI := landau_weighted_actual_integrable (a:=a) k z.1
  apply ae_eq_of_integral_contDiff_smul_eq hI.locallyIntegrable (integrable_const _).locallyIntegrable
  intro g hg hs
  have hT := landau_weighted_test_cont hg.continuous a k
  have A : Tendsto (fun n=>landauPair (landauWeightedTest a k g) (landauToLp L (f n))) atTop
      (𝓝 (landauPair (landauWeightedTest a k g) z.1)) :=
    (landau_pair_continuous _).continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hconv)
  have B := landau_uniform_weighted_integrals hg.continuous
      (fun n=>landau_weighted_tested_integrable k (hf n).1.continuous hg.continuous)
      (landau_kernel_weighted_uniform hL hd hzero hf hconv k)
  have H : (fun n=>landauPair (landauWeightedTest a k g) (landauToLp L (f n))) =
      fun n=>∫ x,g x • landauWeightedCoeff L a k (f n) x ∂landauLineMeasure L :=
    funext (fun n=>landau_weighted_pair_smooth k (hf n).1.continuous hg.continuous)
  rw [H] at A
  rw [← landau_weighted_pair_integral k z.1 hg.continuous]
  exact tendsto_nhds_unique A B

theorem landau_kernel_coeff_actual {L a : ℝ} (hL : 0<L) (hd : a*L=2*Real.pi)
    {z : LandauAmbient L} (hz : z∈landauH1 L) (hzero : landauGraphFirst z=0) (k : ℤ) :
    landauCoeff L a k z.1 =ᵐ[landauLineMeasure L]
      fun x=>(landauIF a k x:ℂ)⁻¹*landauWeightedMean a k z.1 := by
  filter_upwards [landau_kernel_weighted_coeff_actual hL hd hz hzero k] with x hx
  change (landauIF a k x:ℂ)*landauCoeff L a k z.1 x=landauWeightedMean a k z.1 at hx
  have hp : (landauIF a k x:ℂ)≠0 := by exact_mod_cast (landau_IF_pos a k x).ne'
  rw [← hx,← mul_assoc,inv_mul_cancel₀ hp,one_mul]

#print axioms landau_weighted_pair_integral
#print axioms landau_kernel_weighted_coeff_actual
#print axioms landau_kernel_coeff_actual

end
end LLLCharge
