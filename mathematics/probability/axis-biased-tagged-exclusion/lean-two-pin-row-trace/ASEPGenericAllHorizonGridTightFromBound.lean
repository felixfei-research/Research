import ASEPFiniteRangeMarkedAxisCorrectedScaledGridModulus
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000
def asepAllHorizonGridTight {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (F:NNReal→Ω→ℝ):Prop:=
  ∀ε:ℝ,0<ε→∀ζ:ENNReal,0<ζ→∃m₀:ℕ,0<m₀∧∀m≥m₀,∀ᶠT:NNReal in atTop,μ (actualPalmScaledGridModulusEvent F T m ε)≤ζ
theorem asepAllHorizonGridTightFromBound {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (F:NNReal→Ω→ℝ)
    (H:∀ε:ℝ,0<ε→∀δ:ℝ,0<δ→∃C:ℝ,0≤C∧∀m:ℕ,0<m→∀ᶠT:NNReal in atTop,
      μ (actualPalmScaledGridModulusEvent F T m ε)≤ENNReal.ofReal (C*(1/(m:ℝ)+4/(T:ℝ)+4*(m:ℝ)/(T:ℝ)^2))+ENNReal.ofReal δ):
    asepAllHorizonGridTight μ F:=by
  intro ε hε ζ hζ
  by_cases ht:ζ=⊤
  · exact ⟨1,by decide,fun m hm=>Eventually.of_forall fun _=>ht ▸ le_top⟩
  have hz:0<ζ.toReal:=ENNReal.toReal_pos hζ.ne' ht
  obtain ⟨C,hC,hB⟩:=H ε hε (ζ.toReal/4) (by positivity)
  obtain ⟨N,hN⟩:=exists_nat_ge (4*C/ζ.toReal)
  refine ⟨N+1,by omega,?_⟩
  intro m hm
  have hm0:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have hmB:4*C/ζ.toReal≤(m:ℝ):=hN.trans (by exact_mod_cast (show N≤m by omega))
  have hCdiv:C/(m:ℝ)≤ζ.toReal/4:=by
    apply (div_le_iff₀ hm0).mpr
    have H:4*C≤(m:ℝ)*ζ.toReal:=(div_le_iff₀ hz).mp hmB
    linarith
  have hTT:Tendsto (fun T:NNReal=>(T:ℝ)) atTop atTop:=NNReal.tendsto_coe_atTop.2 tendsto_id
  have ht0:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hTT
  have hRest:Tendsto (fun T:NNReal=>C*(4/(T:ℝ)+4*(m:ℝ)/(T:ℝ)^2)) atTop (𝓝 0):=by
    simp_rw [div_eq_mul_inv,←inv_pow]
    simpa using (((ht0.const_mul 4).add ((ht0.pow 2).const_mul (4*(m:ℝ)))).const_mul C)
  filter_upwards [hB m (by omega),hRest.eventually (eventually_lt_nhds (show 0<ζ.toReal/4 by positivity))] with T h1 h2
  apply h1.trans
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  have h3:C*(1/(m:ℝ)+4/(T:ℝ)+4*(m:ℝ)/(T:ℝ)^2)+ζ.toReal/4≤ζ.toReal:=by
    rw [mul_add,mul_add,mul_one_div]
    rw [mul_add] at h2
    linarith
  exact (ENNReal.ofReal_le_ofReal h3).trans_eq (ENNReal.ofReal_toReal ht)
#print axioms asepAllHorizonGridTightFromBound
end
end ASEPTwoPin
