import ASEP1DRankMeshUniformSquare
import Mathlib.MeasureTheory.Function.UniformIntegrable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem uniformSquare_eventuallyL1 {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (f:ℕ→Ω→ℝ) (g:Ω→ℝ) (hf:∀n,Measurable (f n)) (hI:∀n,Integrable (fun a=>(f n a)^2) μ)
    (K:ℝ) (hK:0≤K) (hB:∀n,(∫a,(f n a)^2 ∂μ)≤K)
    (he:∀ᵐa∂μ,∀ᶠn:ℕ in atTop,f n a=g a):
    MemLp g 2 μ∧(Tendsto (fun n=>eLpNorm (f n-g) 1 μ) atTop (𝓝 0)):=by
  have hlim:∀ᵐa∂μ,Tendsto (fun n=>f n a) atTop (𝓝 (g a)):=by
    filter_upwards [he] with a ha
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ=>g a) atTop (𝓝 (g a))).congr' (show (fun _ : ℕ=>g a)=ᶠ[atTop](fun n=>f n a) from Filter.EventuallyEq.symm ha)
  have hgm:AEStronglyMeasurable g μ:=aestronglyMeasurable_of_tendsto_ae atTop (fun n=>(hf n).stronglyMeasurable.aestronglyMeasurable) hlim
  have hBn:∀n,(∫⁻a,ENNReal.ofReal ((f n a)^2) ∂μ)≤ENNReal.ofReal K:=by
    intro n;rw [←ofReal_integral_eq_lintegral_ofReal (hI n) (Eventually.of_forall fun _=>sq_nonneg _)];exact ENNReal.ofReal_le_ofReal (hB n)
  have hf0:∀n,Measurable (fun a=>ENNReal.ofReal ((f n a)^2)):=fun n=>ENNReal.measurable_ofReal.comp ((hf n).pow_const 2)
  have hfat:(∫⁻a,ENNReal.ofReal ((g a)^2) ∂μ)≤ENNReal.ofReal K:=by
    have heq:(fun a=>ENNReal.ofReal ((g a)^2))=ᵐ[μ](fun a=>liminf (fun n=>ENNReal.ofReal ((f n a)^2)) atTop):=by
      filter_upwards [he] with a ha
      symm
      apply Tendsto.liminf_eq
      apply (tendsto_const_nhds : Tendsto (fun _ : ℕ=>ENNReal.ofReal ((g a)^2)) atTop (𝓝 _)).congr'
      filter_upwards [ha] with n hn
      rw [hn]
    rw [lintegral_congr_ae heq]
    exact (lintegral_liminf_le hf0).trans (liminf_le_of_frequently_le (Eventually.of_forall hBn).frequently)
  have hgI:Integrable (fun a=>(g a)^2) μ:=(lintegral_ofReal_ne_top_iff_integrable (hgm.pow 2) (Eventually.of_forall fun _=>sq_nonneg _)).mp (ne_of_lt (hfat.trans_lt ENNReal.ofReal_lt_top))
  have hg:MemLp g 2 μ:=(memLp_two_iff_integrable_sq hgm).mpr hgI
  refine ⟨hg,tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num) (fun n=>(hf n).stronglyMeasurable.aestronglyMeasurable) (hg.mono_exponent (by norm_num)) ?_ hlim⟩
  apply unifIntegrable_of (by norm_num) (by norm_num) (fun n=>(hf n).stronglyMeasurable.aestronglyMeasurable)
  intro ε hε
  let C:NNReal:=((K+1)/ε).toNNReal
  have hc0:0<(K+1)/ε:=div_pos (by linarith) hε
  refine ⟨C,fun n=>?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm]
  calc
    _≤∫⁻a,ENNReal.ofReal (ε/(K+1))*ENNReal.ofReal ((f n a)^2) ∂μ:=by
      apply lintegral_mono
      intro a
      change ‖({x:Ω|C≤‖f n x‖₊}.indicator (f n) a)‖ₑ≤ENNReal.ofReal (ε/(K+1))*ENNReal.ofReal ((f n a)^2)
      by_cases ha:C≤‖f n a‖₊
      · rw [Set.indicator_of_mem (show a∈{x|C≤‖f n x‖₊} from ha),Real.enorm_eq_ofReal_abs,←ENNReal.ofReal_mul (div_nonneg hε.le (by linarith:0≤K+1))]
        apply ENNReal.ofReal_le_ofReal
        have hh:(K+1)/ε≤|f n a|:=by
          have H:((C:ℝ)≤(‖f n a‖₊:ℝ)):=NNReal.coe_le_coe.mpr ha
          simpa [C,Real.coe_toNNReal _ hc0.le,Real.norm_eq_abs] using H
        have hh':K+1≤|f n a| * ε:=(div_le_iff₀ hε).mp hh
        rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith:0<K+1)]
        nlinarith [mul_le_mul_of_nonneg_left hh' (abs_nonneg (f n a)),sq_abs (f n a)]
      · rw [Set.indicator_of_notMem (show a∉{x|C≤‖f n x‖₊} from ha),enorm_zero]
        exact bot_le
    _=ENNReal.ofReal (ε/(K+1))*(∫⁻a,ENNReal.ofReal ((f n a)^2) ∂μ):=lintegral_const_mul _ (hf0 n)
    _≤ENNReal.ofReal (ε/(K+1))*ENNReal.ofReal K:=mul_le_mul_left' (hBn n) _
    _≤ENNReal.ofReal ε:=by
      rw [←ENNReal.ofReal_mul (div_nonneg hε.le (by linarith:0≤K+1))]
      apply ENNReal.ofReal_le_ofReal
      rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith:0<K+1)]
      nlinarith
#print axioms uniformSquare_eventuallyL1
end
end ASEP1D
