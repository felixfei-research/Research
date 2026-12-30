import ASEP1DGenericAsymptoticSquareUI
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem asymptoticSquareUI_of_L2zero {Ω ι:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (l:Filter ι) (X:ι→Ω→ℝ)
    (hX:∀t,MemLp (X t) 2 μ) (hL:Tendsto (fun t=>∫ω,(X t ω)^2∂μ) l (𝓝 0)):
    asymptoticSquareUI μ l X:=by
  intro ε he
  refine ⟨1,by norm_num,?_⟩
  filter_upwards [(tendsto_order.1 hL).2 ε he] with t ht
  intro B hB hμ
  exact (setIntegral_le_integral ((memLp_two_iff_integrable_sq (hX t).aestronglyMeasurable).mp (hX t)) (Eventually.of_forall fun _=>sq_nonneg _)).trans ht.le
theorem asymptoticSquareUI_abs {Ω ι:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (l:Filter ι) (X:ι→Ω→ℝ)
    (hX:asymptoticSquareUI μ l X):asymptoticSquareUI μ l (fun t ω=>|X t ω|):=by
  unfold asymptoticSquareUI at *
  simpa only [sq_abs] using hX
theorem asymptoticSquareUI_add {Ω ι:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (l:Filter ι) (X Y:ι→Ω→ℝ)
    (hXm:∀t,MemLp (X t) 2 μ) (hYm:∀t,MemLp (Y t) 2 μ)
    (hX:asymptoticSquareUI μ l X) (hY:asymptoticSquareUI μ l Y):
    asymptoticSquareUI μ l (fun t ω=>X t ω+Y t ω):=by
  intro ε he
  obtain ⟨δ1,hδ1,H1⟩:=hX (ε/4) (by positivity)
  obtain ⟨δ2,hδ2,H2⟩:=hY (ε/4) (by positivity)
  refine ⟨min δ1 δ2,lt_min hδ1 hδ2,?_⟩
  filter_upwards [H1,H2] with t ht1 ht2
  intro B hB hμ
  have hX1:=ht1 B hB (hμ.trans (min_le_left _ _))
  have hY1:=ht2 B hB (hμ.trans (min_le_right _ _))
  have hXI:Integrable (fun ω=>X t ω^2) μ:=(memLp_two_iff_integrable_sq (hXm t).aestronglyMeasurable).mp (hXm t)
  have hYI:Integrable (fun ω=>Y t ω^2) μ:=(memLp_two_iff_integrable_sq (hYm t).aestronglyMeasurable).mp (hYm t)
  have hXY:= (hXm t).add (hYm t)
  have hI:Integrable (fun ω=>(X t ω+Y t ω)^2) μ:=(memLp_two_iff_integrable_sq hXY.aestronglyMeasurable).mp hXY
  have H:=setIntegral_mono (μ:=μ) (s:=B) hI.integrableOn ((hXI.add hYI).const_mul 2).integrableOn (fun ω=>by
    change (X t ω+Y t ω)^2≤2*(X t ω^2+Y t ω^2)
    nlinarith [sq_nonneg (X t ω-Y t ω)])
  simp only [Pi.add_apply] at H
  rw [integral_const_mul,integral_add hXI.integrableOn hYI.integrableOn] at H
  linarith
theorem asymptoticSquareUI_dom {Ω ι:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (l:Filter ι) (X Y:ι→Ω→ℝ)
    (hXm:∀t,MemLp (X t) 2 μ) (hYm:∀t,MemLp (Y t) 2 μ)
    (hY:asymptoticSquareUI μ l Y) (C:ℝ) (hC:0<C)
    (hDom:∀ᶠt in l,∀ᵐω∂μ,|X t ω|≤C*|Y t ω|):
    asymptoticSquareUI μ l X:=by
  intro ε he
  obtain ⟨δ,hδ,H⟩:=hY (ε/C^2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [H,hDom] with t ht hD
  intro B hB hμ
  have hXI:Integrable (fun ω=>X t ω^2) μ:=(memLp_two_iff_integrable_sq (hXm t).aestronglyMeasurable).mp (hXm t)
  have hYI:Integrable (fun ω=>Y t ω^2) μ:=(memLp_two_iff_integrable_sq (hYm t).aestronglyMeasurable).mp (hYm t)
  have H:=setIntegral_mono_ae_restrict (μ:=μ) (s:=B) hXI.integrableOn (hYI.const_mul (C^2)).integrableOn (ae_restrict_of_ae (hD.mono fun ω h=>by
      have H:=pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs,mul_pow,sq_abs] at H
      exact H))
  rw [integral_const_mul] at H
  exact H.trans ((mul_le_mul_of_nonneg_left (ht B hB hμ) (sq_nonneg C)).trans_eq (by field_simp [hC.ne']))
theorem asymptoticSquareUI_L2zero_of_prob {Ω ι:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ] (l:Filter ι)
    (X:ι→Ω→ℝ) (hXm:∀t,MemLp (X t) 2 μ) (hUI:asymptoticSquareUI μ l X)
    (hP:∀ε:ℝ,0<ε→Tendsto (fun t=>μ {ω|ε< |X t ω|}) l (𝓝 0)):
    Tendsto (fun t=>∫ω,(X t ω)^2∂μ) l (𝓝 0):=by
  apply tendsto_order.2
  refine ⟨fun a ha=>Eventually.of_forall fun t=>ha.trans_le (integral_nonneg fun _=>sq_nonneg _),?_⟩
  intro ε he
  let c:=Real.sqrt (ε/4)
  have hc:0<c:=Real.sqrt_pos.mpr (by positivity)
  obtain ⟨δ,hδ,H⟩:=hUI (ε/4) (by positivity)
  filter_upwards [H,(tendsto_order.1 (hP c hc)).2 δ hδ] with t h1 h2
  have hD:AEMeasurable (fun ω=>|X t ω|) μ:=by simpa [Real.norm_eq_abs] using (hXm t).aestronglyMeasurable.norm.aemeasurable
  let B:={ω|c<hD.mk (fun ω=>|X t ω|) ω}
  have hB:MeasurableSet B:=measurableSet_lt measurable_const hD.measurable_mk
  have hEq:μ B=μ {ω|c< |X t ω|}:=by
    apply measure_congr
    filter_upwards [hD.ae_eq_mk] with ω h
    apply propext
    change c<hD.mk (fun ω=>|X t ω|) ω ↔ c< |X t ω|
    rw [←h]
  have hSmall:μ B≤δ:=hEq.trans_le h2.le
  have H1:=h1 B hB hSmall
  have hXI:Integrable (fun ω=>X t ω^2) μ:=(memLp_two_iff_integrable_sq (hXm t).aestronglyMeasurable).mp (hXm t)
  have H2:(∫ω in Bᶜ,(X t ω)^2∂μ)≤c^2:=by
    have J:=setIntegral_mono_ae_restrict (μ:=μ) (s:=Bᶜ) hXI.integrableOn (integrable_const (c^2)).integrableOn ?_
    · rw [setIntegral_const,smul_eq_mul] at J
      refine J.trans ?_
      have hU:μ.real Bᶜ≤1:=by simpa [Measure.real] using ENNReal.toReal_mono (by norm_num: (1:ENNReal)≠⊤) (show μ Bᶜ≤1 by simpa using measure_mono (μ:=μ) (subset_univ Bᶜ))
      simpa using mul_le_mul_of_nonneg_right hU (sq_nonneg c)
    · apply (ae_restrict_iff' hB.compl).mpr
      filter_upwards [hD.ae_eq_mk] with ω h hw
      have H:|X t ω|≤c:=by change ¬c<hD.mk (fun ω=>|X t ω|) ω at hw;rw [←h] at hw;exact le_of_not_gt hw
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
  rw [←integral_add_compl hB hXI]
  have hc2:c^2=ε/4:=Real.sq_sqrt (by positivity)
  linarith
#print axioms asymptoticSquareUI_of_L2zero
#print axioms asymptoticSquareUI_abs
#print axioms asymptoticSquareUI_add
#print axioms asymptoticSquareUI_dom
#print axioms asymptoticSquareUI_L2zero_of_prob
end
end ASEP1D
