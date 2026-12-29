import ASEPFiniteRangeReferenceCorrectorEndpointNegligible
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem asepFiniteRangeReferenceCorrectorMassPrimitiveNegligible (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (q:Fin 4→ℝ) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity q i≠0) (ε:ℝ) (hε:0<ε):
    Tendsto (fun n:ℕ=>(asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤(((n+1)^10:ℕ):NNReal)∧ε*actualPalmCorrectorGridScale n <
        |asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 ((actualPalmCorrectorGridMass n:ℂ) • actualPalmTaggedCorrectorCloudAllMass (actualPalmCorrectorGridMass n) ρ q k) t a| })
      atTop (𝓝 0):=by
  obtain ⟨C,hC,H⟩:=actualPalmTaggedCorrectorGridNorm ρ hρ q k hv
  have hL:Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hlim:Tendsto (fun n:ℕ=>ENNReal.ofReal ((C/ε)*((n:ℝ)+1)⁻¹)) atTop (𝓝 0):=by
    have HH:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hL.const_mul (C/ε))
    simpa using HH
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall (fun _=>zero_le _))
  filter_upwards [] with n
  let T:NNReal:=((n+1)^10:ℕ)
  let s:=actualPalmCorrectorGridScale n
  let lam:=actualPalmCorrectorGridMass n
  let f:=actualPalmTaggedCorrectorCloudAllMass lam ρ q k
  have hs:0<s:=by unfold s actualPalmCorrectorGridScale;positivity
  have hN:‖f‖≤C*((n:ℝ)+1)^4:=by linarith [H n]
  apply (asepFiniteRangeCloudEnvAdditiveCrudeMaximal D hD ρ hρ hρ1 p hp hpos ((lam:ℂ) • f) T (ε*s) (mul_pos hε hs)).trans
  apply ENNReal.ofReal_le_ofReal
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (actualPalmCorrectorGridMassPositive n)]
  calc
    _≤(T:ℝ)*(lam*(C*((n:ℝ)+1)^4))/(ε*s):=by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN (actualPalmCorrectorGridMassPositive n).le) T.2
    _=(C/ε)*((n:ℝ)+1)⁻¹:=by
      unfold T s lam actualPalmCorrectorGridMass actualPalmCorrectorGridScale
      push_cast
      field_simp

#print axioms asepFiniteRangeReferenceCorrectorMassPrimitiveNegligible
end
end ASEPTwoPin
