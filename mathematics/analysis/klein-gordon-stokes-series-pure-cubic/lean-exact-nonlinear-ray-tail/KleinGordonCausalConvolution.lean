import KleinGordonWienerAlgebra
import Mathlib.Analysis.Convolution

open scoped ENNReal NNReal Convolution
open MeasureTheory Filter Set
namespace KGActual

local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
local instance : (volume : Measure ℝ).IsNegInvariant := ⟨by
  change Measure.map (fun x : ℝ=>-x) volume=volume
  simpa using Real.map_volume_mul_left (a:=(-1:ℝ)) (by norm_num)⟩

/-- Pointwise bounded and Bochner-integrable functions. The condition allows
zero extensions of continuous finite ray segments, including endpoint jumps. -/
def BoundedIntegrable {E : Type*} [NormedAddCommGroup E] (f : ℝ→E) : Prop :=
  Integrable f ∧ ∃ B : ℝ, 0≤B ∧ ∀ t, ‖f t‖≤B

theorem boundedIntegrable_zero {E : Type*} [NormedAddCommGroup E] : BoundedIntegrable (0:ℝ→E) := by
  exact ⟨integrable_zero _ _ _,0,le_rfl,fun _=>by simp⟩

theorem boundedIntegrable_add {E : Type*} [NormedAddCommGroup E] {f g : ℝ→E}
    (hf : BoundedIntegrable f) (hg : BoundedIntegrable g) : BoundedIntegrable (f+g) := by
  obtain ⟨hi,B,hB,hb⟩ := hf
  obtain ⟨hj,C,hC,hc⟩ := hg
  exact ⟨hi.add hj,B+C,add_nonneg hB hC,fun t=>(norm_add_le _ _).trans (add_le_add (hb t) (hc t))⟩

theorem boundedIntegrable_neg {E : Type*} [NormedAddCommGroup E] {f : ℝ→E}
    (hf : BoundedIntegrable f) : BoundedIntegrable (-f) := by
  obtain ⟨hi,B,hB,hb⟩ := hf
  exact ⟨hi.neg,B,hB,by simpa only [Pi.neg_apply,norm_neg] using hb⟩

theorem boundedIntegrable_sub {E : Type*} [NormedAddCommGroup E] {f g : ℝ→E}
    (hf : BoundedIntegrable f) (hg : BoundedIntegrable g) : BoundedIntegrable (f-g) := by
  rw [sub_eq_add_neg]
  exact boundedIntegrable_add hf (boundedIntegrable_neg hg)

theorem boundedIntegrable_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ→E} (hf : BoundedIntegrable f) (z : ℂ) :
    BoundedIntegrable (z • f) := by
  obtain ⟨hi,B,hB,hb⟩ := hf
  refine ⟨hi.smul z,‖z‖*B,by positivity,?_⟩
  intro t
  rw [Pi.smul_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left (hb t) (norm_nonneg _)

theorem boundedIntegrable_norm {E : Type*} [NormedAddCommGroup E] {f : ℝ→E}
    (hf : BoundedIntegrable f) : BoundedIntegrable (fun t=>‖f t‖) := by
  obtain ⟨hi,B,hB,hb⟩ := hf
  exact ⟨hi.norm,B,hB,fun t=>by simpa using hb t⟩

/-- Everywhere pointwise Bochner convolution existence for bounded-integrable
inputs, not merely an almost-everywhere identity. -/
theorem boundedIntegrable_convolution_exists {E F G 𝕜 : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
    (L : E→L[𝕜] F→L[𝕜] G) {f : ℝ→E} {g : ℝ→F} (hf : BoundedIntegrable f) (hg : BoundedIntegrable g) (x : ℝ) :
    ConvolutionExistsAt f g x L volume := by
  obtain ⟨hi,B,hB,hb⟩ := hg
  change Integrable (fun t=>L (f t) (g (x-t)))
  apply ((hf.1.norm.const_mul ‖L‖).mul_const B).mono'
    (hf.1.aestronglyMeasurable.convolution_integrand_snd L hi.aestronglyMeasurable x)
  apply Eventually.of_forall
  intro t
  exact (L.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left (hb _) (by positivity))

theorem boundedIntegrable_convolution_norm {E F G 𝕜 : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] [NormedSpace ℝ G]
    (L : E→L[𝕜] F→L[𝕜] G) {f : ℝ→E} {g : ℝ→F} (hf : BoundedIntegrable f) (hg : Integrable g)
    (B : ℝ) (hB : 0≤B) (hb : ∀ t,‖g t‖≤B) (x : ℝ) :
    ‖(f ⋆[L] g) x‖≤‖L‖*(∫ t,‖f t‖)*B := by
  unfold MeasureTheory.convolution
  refine (norm_integral_le_integral_norm _).trans ?_
  have hex := boundedIntegrable_convolution_exists L hf ⟨hg,B,hB,hb⟩ x
  calc
    _ ≤ ∫ t, ‖L‖*‖f t‖*B := by
      apply integral_mono hex.norm ((hf.1.norm.const_mul ‖L‖).mul_const B)
      intro t
      exact (L.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left (hb _) (by positivity))
    _ = _ := by rw [integral_mul_const,integral_const_mul]

theorem boundedIntegrable_convolution {E F G 𝕜 : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] [NormedSpace ℝ G]
    (L : E→L[𝕜] F→L[𝕜] G) {f : ℝ→E} {g : ℝ→F} (hf : BoundedIntegrable f) (hg : BoundedIntegrable g) :
    BoundedIntegrable (f ⋆[L] g) := by
  obtain ⟨hi,B,hB,hb⟩ := hg
  refine ⟨hf.1.integrable_convolution L hi,‖L‖*(∫ t,‖f t‖)*B,?_,boundedIntegrable_convolution_norm L hf hi B hB hb⟩
  exact mul_nonneg (mul_nonneg L.opNorm_nonneg (integral_nonneg (fun _=>norm_nonneg _))) hB

noncomputable def rayConv (f g : ℝ→Wiener) : ℝ→Wiener := f ⋆[wienerConvolutionCLM] g

theorem rayConv_apply (f g : ℝ→Wiener) (x : ℝ) : rayConv f g x = ∫ t,wienerConvolution (f t) (g (x-t)) := rfl

theorem rayConv_boundedIntegrable {f g : ℝ→Wiener} (hf : BoundedIntegrable f) (hg : BoundedIntegrable g) :
    BoundedIntegrable (rayConv f g) := boundedIntegrable_convolution _ hf hg

theorem rayConv_comm (f g : ℝ→Wiener) : rayConv f g=rayConv g f := by
  unfold rayConv
  funext x
  rw [MeasureTheory.convolution_eq_swap]
  apply integral_congr_ae
  exact Eventually.of_forall (fun _=>wienerConvolution_comm _ _)

theorem rayConv_assoc (f g h : ℝ→Wiener) (hf : BoundedIntegrable f) (hg : BoundedIntegrable g) (hh : BoundedIntegrable h) :
    rayConv (rayConv f g) h=rayConv f (rayConv g h) := by
  funext x
  unfold rayConv
  apply MeasureTheory.convolution_assoc wienerConvolutionCLM wienerConvolutionCLM wienerConvolutionCLM wienerConvolutionCLM (fun x y z=>wienerConvolution_assoc x y z) hf.1.aestronglyMeasurable hg.1.aestronglyMeasurable hh.1.aestronglyMeasurable
  · exact Eventually.of_forall (boundedIntegrable_convolution_exists _ hf hg)
  · exact Eventually.of_forall (boundedIntegrable_convolution_exists _ (boundedIntegrable_norm hg) (boundedIntegrable_norm hh))
  · exact boundedIntegrable_convolution_exists _ (boundedIntegrable_norm hf) (boundedIntegrable_convolution _ (boundedIntegrable_norm hg) (boundedIntegrable_norm hh)) x

theorem rayConv_add_right (f g h : ℝ→Wiener) (hf : BoundedIntegrable f) (hg : BoundedIntegrable g) (hh : BoundedIntegrable h) :
    rayConv f (g+h)=rayConv f g+rayConv f h := by
  unfold rayConv
  exact ConvolutionExists.distrib_add (fun x=>boundedIntegrable_convolution_exists wienerConvolutionCLM hf hg x) (fun x=>boundedIntegrable_convolution_exists wienerConvolutionCLM hf hh x)

theorem rayConv_add_left (f g h : ℝ→Wiener) (hf : BoundedIntegrable f) (hg : BoundedIntegrable g) (hh : BoundedIntegrable h) :
    rayConv (f+g) h=rayConv f h+rayConv g h := by
  rw [rayConv_comm (f+g) h,rayConv_add_right h f g hh hf hg,rayConv_comm h f,rayConv_comm h g]

theorem rayConv_zero_left (f : ℝ→Wiener) : rayConv 0 f=0 := by unfold rayConv;simp

theorem rayConv_zero_right (f : ℝ→Wiener) : rayConv f 0=0 := by unfold rayConv;simp

/-- Causal support bound: no convolution can carry signal strictly below the
sum of the starting support times. It includes the endpoint if each input is
zero through its own starting time. -/
theorem rayConv_support_lower (f g : ℝ→Wiener) (a b x : ℝ)
    (hf : ∀ s,s<a→f s=0) (hg : ∀ s,s<b→g s=0) (hx : x<a+b) : rayConv f g x=0 := by
  rw [rayConv_apply]
  have he (s : ℝ) : wienerConvolution (f s) (g (x-s))=0 := by
    by_cases hs : s<a
    · rw [hf s hs,wienerConvolution_zero_left]
    · rw [hg (x-s) (by linarith),wienerConvolution_zero_right]
  simp [he]

theorem rayConv_support_through (f g : ℝ→Wiener) (a b x : ℝ)
    (hf : ∀ s,s≤a→f s=0) (hg : ∀ s,s<b→g s=0) (hx : x≤a+b) : rayConv f g x=0 := by
  rw [rayConv_apply]
  have he (s : ℝ) : wienerConvolution (f s) (g (x-s))=0 := by
    by_cases hs : s≤a
    · rw [hf s hs,wienerConvolution_zero_left]
    · rw [hg (x-s) (by linarith),wienerConvolution_zero_right]
  simp [he]

end KGActual

#print axioms KGActual.boundedIntegrable_convolution_exists
#print axioms KGActual.rayConv_assoc
#print axioms KGActual.rayConv_support_through
