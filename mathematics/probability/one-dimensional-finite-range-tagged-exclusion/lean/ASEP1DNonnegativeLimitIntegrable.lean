import ASEP1DAmbientRateMeasurable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem nonnegative_aeEventual_integrable {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (f:ℕ→Ω→ℝ) (g:Ω→ℝ) (C:ℝ)
    (hI:∀n,Integrable (f n) μ) (hN:∀n,∀ᵐa∂μ,0≤f n a) (hB:∀n,(∫a,f n a ∂μ)≤C)
    (hlim:∀ᵐa∂μ,∀ᶠn:ℕ in atTop,f n a=g a):
    Integrable g μ:=by
  have ht:∀ᵐa∂μ,Tendsto (fun n=>f n a) atTop (𝓝 (g a)):=by
    filter_upwards [hlim] with a ha
    exact tendsto_const_nhds.congr' (ha.mono fun n hn=>hn.symm)
  have hgm:=aestronglyMeasurable_of_tendsto_ae atTop (fun n=>(hI n).aestronglyMeasurable) ht
  have hgn:∀ᵐa∂μ,0≤g a:=by
    filter_upwards [hlim,ae_all_iff.mpr hN] with a ha hb
    obtain ⟨n,hn⟩:=ha.exists
    rw [←hn];exact hb n
  have hLn:∀n,(∫⁻a,ENNReal.ofReal (f n a) ∂μ)≤ENNReal.ofReal C:=by
    intro n
    rw [←ofReal_integral_eq_lintegral_ofReal (hI n) (hN n)]
    exact ENNReal.ofReal_le_ofReal (hB n)
  have hL:(∫⁻a,ENNReal.ofReal (g a) ∂μ)≤ENNReal.ofReal C:=by
    have he:(fun a=>ENNReal.ofReal (g a))=ᵐ[μ](fun a=>liminf (fun n=>ENNReal.ofReal (f n a)) atTop):=by
      filter_upwards [hlim] with a ha
      symm;apply Tendsto.liminf_eq
      exact tendsto_const_nhds.congr' (ha.mono fun n hn=>by dsimp only;rw [hn])
    rw [lintegral_congr_ae he]
    exact (lintegral_liminf_le' (fun n=>(hI n).aemeasurable.ennreal_ofReal)).trans (liminf_le_of_frequently_le (Eventually.of_forall hLn).frequently)
  exact (lintegral_ofReal_ne_top_iff_integrable hgm hgn).mp (ne_of_lt (hL.trans_lt ENNReal.ofReal_lt_top))
#print axioms nonnegative_aeEventual_integrable
end
end ASEP1D
