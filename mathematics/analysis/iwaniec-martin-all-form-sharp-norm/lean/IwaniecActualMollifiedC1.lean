import IwaniecActualMollifierCutoffJet
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Actual Haar convolution of an arbitrary L² field by a genuine
periodic C¹ kernel: differentiability is derived under the integral
from the actual kernel, rather than a smooth representative premise. -/
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "μ" => actualTorusHaar d
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

theorem actual_torus_kernel_translate_integrable (ρ : C(ActualTorus d,ℝ))
    (z : H2 μ U) (q : ActualTorus d) :
    Integrable (fun r=>ρ (r-q) • z r) μ := by
  have hz : Integrable (z:ActualTorus d→U) μ :=
    memLp_one_iff_integrable.mp ((Lp.memLp z).mono_exponent (by norm_num))
  apply (hz.norm.const_mul ‖ρ‖).mono'
    (((ρ.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable).smul (Lp.aestronglyMeasurable z))
  filter_upwards [] with r
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm ρ (r-q)) (norm_nonneg _)

def actualTorusConvolution (ρ : C(ActualTorus d,ℝ)) (z : H2 μ U) :
    C(ActualTorus d,U) where
  toFun q := ∫ r,ρ (r-q) • z r ∂μ
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro q
    have hz : Integrable (z:ActualTorus d→U) μ :=
      memLp_one_iff_integrable.mp ((Lp.memLp z).mono_exponent (by norm_num))
    apply tendsto_integral_filter_of_dominated_convergence (fun r=>‖ρ‖*‖z r‖)
    · exact Eventually.of_forall (fun q=>(actual_torus_kernel_translate_integrable ρ z q).aestronglyMeasurable)
    · exact Eventually.of_forall (fun q=>Eventually.of_forall (fun r=>by
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm ρ (r-q)) (norm_nonneg _)))
    · exact hz.norm.const_mul _
    · filter_upwards [] with r
      exact (((ρ.continuous.comp (continuous_const.sub continuous_id)).tendsto q)).smul tendsto_const_nhds

theorem actualTorusFold_neg (x : d→ℝ) :
    actualTorusFold (-x)= -actualTorusFold x := by
  have h := actualTorusFold_add (-x) x
  rw [neg_add_cancel] at h
  have h0 : actualTorusFold (0:d→ℝ)=0 := by funext j; simp [actualTorusFold]
  rw [h0] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem actualTorusFold_sub (x y : d→ℝ) :
    actualTorusFold (x-y)=actualTorusFold x-actualTorusFold y := by
  rw [sub_eq_add_neg,actualTorusFold_add,actualTorusFold_neg,sub_eq_add_neg]

theorem actual_kernel_negative_direction_derivative (ρ : ActualTorusC1Test d ℝ)
    (r : ActualTorus d) (x : d→ℝ) (j : d) (t : ℝ) :
    HasDerivAt (fun s=>ρ.value (r-actualTorusFold
      (x+s • (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ))))
      (-ρ.jet j (r-actualTorusFold (x+t • (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ)))) t := by
  obtain ⟨u,rfl⟩ := actualTorusFold_surjective r
  let e := (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ)
  have h := ρ.derivative (u-(x+t • e)) j
  have h' : HasDerivAt (fun s=>ρ.value (actualTorusFold ((u-(x+t • e))+s • e)))
      (ρ.jet j (actualTorusFold (u-(x+t • e)))) (t-t) := by simpa [e] using h
  have ht : HasDerivAt (fun s : ℝ=>t-s) (-1:ℝ) t := by simpa using (hasDerivAt_id t).const_sub t
  have hh := h'.comp t ht
  convert hh using 1
  · funext s
    change ρ.value (actualTorusFold u-actualTorusFold (x+s • e)) =
      ρ.value (actualTorusFold (u-(x+t • e)+(t-s) • e))
    rw [←actualTorusFold_sub]
    congr 1
    rw [sub_smul]
    abel
  · simp only [mul_neg, mul_one]
    rw [actualTorusFold_sub]

theorem actual_convolution_direction_derivative (ρ : ActualTorusC1Test d ℝ)
    (z : H2 μ U) (x : d→ℝ) (j : d) :
    HasDerivAt (fun t : ℝ=>actualTorusConvolution ρ.value z
      (actualTorusFold (x+t • (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ))))
      (-actualTorusConvolution (ρ.jet j) z (actualTorusFold x)) 0 := by
  let e := (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ)
  let F (t : ℝ) (r : ActualTorus d) := ρ.value (r-actualTorusFold (x+t • e)) • z r
  let F' (t : ℝ) (r : ActualTorus d) := (-ρ.jet j (r-actualTorusFold (x+t • e))) • z r
  have hz : Integrable (z:ActualTorus d→U) μ :=
    memLp_one_iff_integrable.mp ((Lp.memLp z).mono_exponent (by norm_num))
  have hM : ∀ᶠ t : ℝ in 𝓝 0,AEStronglyMeasurable (F t) μ :=
    Eventually.of_forall (fun t=>(actual_torus_kernel_translate_integrable ρ.value z _).aestronglyMeasurable)
  have hI : Integrable (F 0) μ := actual_torus_kernel_translate_integrable ρ.value z _
  have hM' : AEStronglyMeasurable (F' 0) μ :=
    (((ρ.jet j).continuous.comp (continuous_id.sub continuous_const)).neg.aestronglyMeasurable).smul (Lp.aestronglyMeasurable z)
  have hB : ∀ᵐ r ∂μ,∀ t∈Metric.ball (0:ℝ) 1,‖F' t r‖≤‖ρ.jet j‖*‖z r‖ :=
    Eventually.of_forall (fun r t _=>by
      dsimp [F']
      rw [norm_smul,norm_neg]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _))
  have hd : ∀ᵐ r ∂μ,∀ t∈Metric.ball (0:ℝ) 1, HasDerivAt (fun s=>F s r) (F' t r) t :=
    Eventually.of_forall (fun r t _=>(actual_kernel_negative_direction_derivative ρ r x j t).smul_const (z r))
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le («μ»:=μ) (F:=F) (F':=F')
    (bound:=fun r=>‖ρ.jet j‖*‖z r‖) (by norm_num : (0:ℝ)<1) hM hI hM' hB
      (hz.norm.const_mul _) hd).2
  have he : (∫ r,F' 0 r ∂μ)= -actualTorusConvolution (ρ.jet j) z (actualTorusFold x) := by
    change (∫ r,(-ρ.jet j (r-actualTorusFold (x+(0:ℝ) • e))) • z r ∂μ) =
      -(∫ r,ρ.jet j (r-actualTorusFold x) • z r ∂μ)
    simp_rw [zero_smul,add_zero,neg_smul,integral_neg]
  rw [he] at hh
  exact hh

def actualMollifiedC1 (ρ : ActualTorusC1Test d ℝ) (z : H2 μ U) :
    ActualTorusC1Test d U where
  value := actualTorusConvolution ρ.value z
  jet j := -actualTorusConvolution (ρ.jet j) z
  derivative x j := actual_convolution_direction_derivative ρ z x j

#print axioms IwaniecMartin.actual_kernel_negative_direction_derivative
#print axioms IwaniecMartin.actual_convolution_direction_derivative
#print axioms IwaniecMartin.actualMollifiedC1
end IwaniecMartin
