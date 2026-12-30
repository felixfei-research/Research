import ASEP1DPhysicalTerminalEnvelope
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
def asymptoticSquareUI {Ω ι:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (l:Filter ι) (X:ι→Ω→ℝ):Prop:=
  ∀ε:ℝ,0<ε→∃δ:ENNReal,0<δ∧∀ᶠt in l,∀B:Set Ω,MeasurableSet B→μ B≤δ→(∫ω in B,(X t ω)^2∂μ)≤ε
theorem asymptoticSquareUI_of_approx {Ω ι:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ] (l:Filter ι)
    (X:ι→Ω→ℝ) (hX:∀t,MemLp (X t) 2 μ)
    (hApprox:∀ε:ℝ,0<ε→∃Y:ι→Ω→ℝ,∃C:ℝ,0≤C∧∀ᶠt in l,MemLp (Y t) 2 μ∧
      (∫ω,(X t ω-Y t ω)^2∂μ)≤ε∧Integrable (fun ω=>(Y t ω)^4) μ∧(∫ω,(Y t ω)^4∂μ)≤C):
    asymptoticSquareUI μ l X:=by
  intro ε he
  obtain ⟨Y,C,hC,hY⟩:=hApprox (ε/8) (by positivity)
  let K:=Real.sqrt (8*C/ε+1)
  have hK:0<K:=Real.sqrt_pos.mpr (by positivity)
  have hKsq:K^2=8*C/ε+1:=Real.sq_sqrt (by positivity)
  have hKbound:2*C/K^2≤ε/4:=by
    apply (div_le_iff₀ (sq_pos_of_pos hK)).mpr
    rw [hKsq,mul_add]
    have H:ε/4*(8*C/ε)=2*C:=by field_simp;ring
    rw [H];linarith
  let δ:=ENNReal.ofReal (ε/(4*K^2))
  have hδ:0<δ:=ENNReal.ofReal_pos.mpr (by positivity)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hY] with t ht
  intro B hB hμ
  have hI:Integrable (fun ω=>(X t ω)^2) μ:=(memLp_two_iff_integrable_sq (hX t).aestronglyMeasurable).mp (hX t)
  have hD:Integrable (fun ω=>(X t ω-Y t ω)^2) μ:=(memLp_two_iff_integrable_sq ((hX t).sub ht.1).aestronglyMeasurable).mp ((hX t).sub ht.1)
  have hPoint(ω:Ω):(X t ω)^2≤2*(X t ω-Y t ω)^2+(2/K^2)*(Y t ω)^4+2*K^2:=by
    have H:(X t ω)^2≤2*(X t ω-Y t ω)^2+2*(Y t ω)^2:=by nlinarith [sq_nonneg (X t ω-2*Y t ω)]
    have J:2*(Y t ω)^2≤(2/K^2)*(Y t ω)^4+2*K^2:=by
      have H:2*(Y t ω)^2*K^2≤2*(Y t ω)^4+2*K^2*K^2:=by nlinarith [sq_nonneg ((Y t ω)^2-K^2)]
      have H2:2*(Y t ω)^2≤(2*(Y t ω)^4+2*K^2*K^2)/K^2:=(le_div_iff₀ (sq_pos_of_pos hK)).mpr H
      convert H2 using 1 <;> field_simp [hK.ne'] <;> ring
    linarith
  have hJ:=setIntegral_mono (μ:=μ) (s:=B) hI.integrableOn (((hD.const_mul 2).add (ht.2.2.1.const_mul (2/K^2))).add (integrable_const (2*K^2))).integrableOn hPoint
  have hDI:(∫ω in B,(X t ω-Y t ω)^2∂μ)≤∫ω,(X t ω-Y t ω)^2∂μ:=setIntegral_le_integral hD (Eventually.of_forall fun _=>sq_nonneg _)
  have hYI:(∫ω in B,(Y t ω)^4∂μ)≤∫ω,(Y t ω)^4∂μ:=setIntegral_le_integral ht.2.2.1 (Eventually.of_forall fun _=>by positivity)
  have hμ':μ.real B≤ε/(4*K^2):=by
    have H:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ
    simpa [δ,Measure.real,ENNReal.toReal_ofReal (show 0≤ε/(4*K^2) by positivity)] using H
  simp only [Pi.add_apply] at hJ
  have J1:=integral_add (((hD.const_mul 2).add (ht.2.2.1.const_mul (2/K^2))).integrableOn (s:=B)) ((integrable_const (2*K^2)).integrableOn (s:=B))
  have J2:=integral_add ((hD.const_mul 2).integrableOn (s:=B)) ((ht.2.2.1.const_mul (2/K^2)).integrableOn (s:=B))
  simp only [Pi.add_apply] at J1 J2
  rw [J1,J2,integral_const_mul,integral_const_mul,setIntegral_const,smul_eq_mul] at hJ
  have H1:2*(∫ω in B,(X t ω-Y t ω)^2∂μ)≤ε/4:=by linarith [ht.2.1]
  have H2:(2/K^2)*(∫ω in B,(Y t ω)^4∂μ)≤ε/4:=by
    apply (mul_le_mul_of_nonneg_left (hYI.trans ht.2.2.2) (by positivity)).trans
    convert hKbound using 1 <;> ring
  have H3:(μ.real B)*(2*K^2)≤ε/2:=by
    apply (mul_le_mul_of_nonneg_right hμ' (by positivity)).trans_eq
    field_simp <;> norm_num
  linarith
#print axioms asymptoticSquareUI_of_approx
end
end ASEP1D
