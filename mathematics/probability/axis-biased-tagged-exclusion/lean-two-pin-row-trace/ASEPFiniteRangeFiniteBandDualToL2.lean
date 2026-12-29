import ASEPFiniteRangeConstructedFiniteDegreeGenerator
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem asepFiniteRangeFiniteBandDualToL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (f:GlobalCloudL2) (hf:actualDegreeAtMost m f)
    (K:ℝ) (hK:0≤K)
    (hdual:∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ a.1 f‖≤K*Real.sqrt (actualPalmGraphEnergy a)):
    ‖f‖≤K*Real.sqrt (26*((m+1:ℕ):ℝ)*(∑j:Fin 4,|p j|)):=by
  let C:=26*((m+1:ℕ):ℝ)*(∑j:Fin 4,|p j|)
  have hC:0≤C:=by unfold C;positivity
  obtain ⟨a,ha,he⟩:=actualPalmDegreeGraphFirstRangeContains ρ hρ hρ1 p hp hpos m f hf
  have haG:=actualPalmDegreeGraphClosedSubset ρ p m ha
  have hnorm:=actualPalmDegreeGraphNormBound ρ hρ hρ1 p hp hpos m a ha
  have hE:actualPalmGraphEnergy a≤C*‖f‖^2:=by
    unfold actualPalmGraphEnergy
    have h1:-(inner ℂ a.1 a.2).re≤‖inner ℂ a.1 a.2‖:=by
      simpa only [Complex.neg_re,norm_neg] using Complex.re_le_norm (-inner ℂ a.1 a.2)
    apply h1.trans
    calc
      _≤‖a.1‖*‖a.2‖:=norm_inner_le_norm _ _
      _≤‖a.1‖*(C*‖a.1‖):=mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
      _=_:=by rw [he];ring
  have hS:Real.sqrt (actualPalmGraphEnergy a)≤Real.sqrt C*‖f‖:=by
    rw [←Real.sqrt_sq (norm_nonneg f),←Real.sqrt_mul hC]
    exact Real.sqrt_le_sqrt hE
  have h:= (hdual a haG).trans (mul_le_mul_of_nonneg_left hS hK)
  rw [he,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at h
  change ‖f‖≤K*Real.sqrt C
  by_cases hzero:‖f‖=0
  · exact hzero ▸ (by positivity:0≤K*Real.sqrt C)
  · have hposf:0<‖f‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    apply le_of_mul_le_mul_right _ hposf
    simpa only [pow_two,mul_assoc] using h

#print axioms asepFiniteRangeFiniteBandDualToL2
end
end ASEPTwoPin
