import ASEP1DRankVariationMeshFourth
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2400000
theorem eventuallyFourth_bound {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (f:ℕ→Ω→ℝ) (g:Ω→ℝ) (hf:∀n,Measurable (f n)) (hI:∀n,Integrable (fun a=>(1+f n a)^4) μ)
    (K:ℝ) (hK:0≤K) (hB:∀n,(∫a,(1+f n a)^4∂μ)≤K)
    (he:∀ᵐa∂μ,∀ᶠn:ℕ in atTop,f n a=g a):
    Integrable (fun a=>(1+g a)^4) μ∧(∫a,(1+g a)^4∂μ)≤K:=by
  have hlim:∀ᵐa∂μ,Tendsto (fun n=>f n a) atTop (𝓝 (g a)):=by
    filter_upwards [he] with a ha
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ=>g a) atTop (𝓝 (g a))).congr' (show (fun _ : ℕ=>g a)=ᶠ[atTop](fun n=>f n a) from Filter.EventuallyEq.symm ha)
  have hgm:AEStronglyMeasurable g μ:=aestronglyMeasurable_of_tendsto_ae atTop (fun n=>(hf n).stronglyMeasurable.aestronglyMeasurable) hlim
  have hN(x:ℝ):0≤(1+x)^4:=by positivity
  have hBn:∀n,(∫⁻a,ENNReal.ofReal ((1+f n a)^4)∂μ)≤ENNReal.ofReal K:=by
    intro n;rw [←ofReal_integral_eq_lintegral_ofReal (hI n) (Eventually.of_forall fun _=>hN _)];exact ENNReal.ofReal_le_ofReal (hB n)
  have hf0:∀n,Measurable (fun a=>ENNReal.ofReal ((1+f n a)^4)):=fun n=>ENNReal.measurable_ofReal.comp ((measurable_const.add (hf n)).pow_const 4)
  have hfat:(∫⁻a,ENNReal.ofReal ((1+g a)^4)∂μ)≤ENNReal.ofReal K:=by
    have heq:(fun a=>ENNReal.ofReal ((1+g a)^4))=ᵐ[μ](fun a=>liminf (fun n=>ENNReal.ofReal ((1+f n a)^4)) atTop):=by
      filter_upwards [he] with a ha
      symm
      apply Tendsto.liminf_eq
      apply (tendsto_const_nhds : Tendsto (fun _ : ℕ=>ENNReal.ofReal ((1+g a)^4)) atTop (𝓝 _)).congr'
      filter_upwards [ha] with n hn
      rw [hn]
    rw [lintegral_congr_ae heq]
    exact (lintegral_liminf_le hf0).trans (liminf_le_of_frequently_le (Eventually.of_forall hBn).frequently)
  have hgi:Integrable (fun a=>(1+g a)^4) μ:=(lintegral_ofReal_ne_top_iff_integrable (aestronglyMeasurable_const.add hgm |>.pow 4) (Eventually.of_forall fun _=>hN _)).mp (ne_of_lt (hfat.trans_lt ENNReal.ofReal_lt_top))
  refine ⟨hgi,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun _=>hN _)] at hfat
  exact (ENNReal.ofReal_le_ofReal_iff hK).mp hfat
#print axioms eventuallyFourth_bound
end
end ASEP1D
