import ASEP1DHeightScaleEventual
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
theorem heightScaleBound_tendsto (C₀ C₁ ε:ℝ) (he:0<ε):
    Tendsto (fun n:ℕ=>C₀/(n:ℝ)+C₁*(n:ℝ)^96*Real.exp (-(ε^2/200)*(n:ℝ))) atTop (𝓝 0):=by
  have hnat:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have h1:Tendsto (fun n:ℕ=>C₀/(n:ℝ)) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hnat).const_mul C₀
  let a:=ε^2/200
  have ha:0<a:=by unfold a;positivity
  have H: Tendsto (fun n:ℕ=>(a*(n:ℝ))^96*Real.exp (-(a*(n:ℝ)))) atTop (𝓝 0):=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 96).comp (hnat.const_mul_atTop ha)
  have H1:=H.const_mul (C₁/a^96)
  have h2:Tendsto (fun n:ℕ=>C₁*(n:ℝ)^96*Real.exp (-(ε^2/200)*(n:ℝ))) atTop (𝓝 0):=by
    have H2:Tendsto (fun n:ℕ=>(C₁/a^96)*((a*(n:ℝ))^96*Real.exp (-(a*(n:ℝ))))) atTop (𝓝 0):=by simpa using H1
    convert H2 using 1
    ext n
    change C₁*(n:ℝ)^96*Real.exp (-(ε^2/200)*(n:ℝ))=(C₁/a^96)*((a*(n:ℝ))^96*Real.exp (-(a*(n:ℝ))))
    rw [show -(a*(n:ℝ))= -(ε^2/200)*(n:ℝ) by unfold a;ring,mul_pow]
    field_simp [ha.ne']
  simpa using h1.add h2
theorem heightOffCharacteristic_scaleLimit (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (K:ℤ) (hK:1≤K) (hZ:∀z∈S,|z|≤K) (v:ℝ) (ε:ℝ) (he:0<ε):
    Tendsto (fun n:ℕ=>(pathLaw S ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤heightScaleHorizon n∧ε*(n:ℝ)^12 < |heightOffCharacteristicDifference S p ρ v a t|}) atTop (𝓝 0):=by
  obtain ⟨B,hB⟩:=exists_nat_gt (max |v| (max |heightCharacteristic S ρ p| |v-heightCharacteristic S ρ p|))
  have hBv:|v|≤(B:ℝ):=(le_max_left _ _).trans hB.le
  have hBc:|heightCharacteristic S ρ p|≤(B:ℝ):=(le_max_left _ _).trans ((le_max_right _ _).trans hB.le)
  have hBvc:|v-heightCharacteristic S ρ p|≤(B:ℝ):=(le_max_right _ _).trans ((le_max_right _ _).trans hB.le)
  obtain ⟨C₀,C₁,hC₀,hC₁,H⟩:=heightScaleMaximal S hS hSym ρ hρ hρ1 p hp hpos hgen K hK hZ v B hBv hBc hBvc ε he
  let F:=fun n:ℕ=>(pathLaw S ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤heightScaleHorizon n∧ε*(n:ℝ)^12 < |heightOffCharacteristicDifference S p ρ v a t|}
  let G:=fun n:ℕ=>ENNReal.ofReal (C₀/(n:ℝ)+C₁*(n:ℝ)^96*Real.exp (-(ε^2/200)*(n:ℝ)))
  have hG:Tendsto G atTop (𝓝 0):=by simpa [G] using ENNReal.tendsto_ofReal (heightScaleBound_tendsto C₀ C₁ ε he)
  have hρ0:ENNReal.ofReal ρ≠0:=ne_of_gt (ENNReal.ofReal_pos.mpr hρ)
  have hρtop:ENNReal.ofReal ρ≠⊤:=ENNReal.ofReal_ne_top
  have hlim:Tendsto (fun n:ℕ=>ENNReal.ofReal ρ*F n) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG
    · exact Filter.Eventually.of_forall fun _=>bot_le
    · filter_upwards [heightScaleEventual S p ρ K hZ ε he] with n hn
      exact H n hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
  have hlim':=ENNReal.Tendsto.const_mul (a:=(ENNReal.ofReal ρ)⁻¹) hlim (Or.inr (by simpa using hρ0))
  simpa [F,←mul_assoc,ENNReal.inv_mul_cancel hρ0 hρtop] using hlim'
#print axioms heightScaleBound_tendsto
#print axioms heightOffCharacteristic_scaleLimit
end
end ASEP1D
