import ASEP1DMarkedEnvMaximalDistance
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3500000
theorem lineMarkedEnv_driftTerminalError (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (B:LineCylinderSpace) (j₀:LineJumpL2 ρ hρ hρ1 S) (F:ℕ→LineCylinderSpace)
    (hJ:Tendsto (fun n=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j₀))
    (T:NNReal) (hT:0<T) (M:LinePathL2 S ρ hρ hρ1 p hp)
    (hM:Tendsto (fun n=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ (F n) T) atTop (𝓝 M))
    (u:LineL2 ρ hρ hρ1) (j:LineJumpL2 ρ hρ hρ1 S) (G:ℕ→LineCylinderSpace)
    (hG:Tendsto (fun k=>(lineCylinderToLp ρ hρ hρ1 (G k),lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS p hp L hL hZ (G k)))) atTop
      (𝓝 (u,((T:ℝ)⁻¹)•u-lineCylinderToLp ρ hρ hρ1 B)))
    (hj:Tendsto (fun k=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (G k)) atTop (𝓝 j)):
    ‖M-lineCylinderIntegralL2 true S ρ hρ hρ1 p hp B T‖/Real.sqrt (T:ℝ)≤
      ‖j₀-j‖+3*(Real.sqrt ((T:ℝ)⁻¹)*‖u‖):=by
  let b:=lineCylinderToLp ρ hρ hρ1 B
  let lam:ℝ:=(T:ℝ)⁻¹
  have ht:0<(T:ℝ):=by exact_mod_cast hT
  have hlam:0<lam:=inv_pos.mpr ht
  let P:=lineObservedPullback true S hS ρ hρ hρ1 p hp hpos T
  let Q:=lineObservedPullback true S hS ρ hρ hρ1 p hp hpos 0
  obtain ⟨K,I,hKB,hIB,hK,hI,hE⟩:=lineGraphEndpoint_boundedFactorizationExactBoth true S hS ρ hρ hρ1 p hp hpos L hL hZ T
  have HK:Tendsto (fun n=>K (lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n))) atTop (𝓝 (K j₀)):=K.continuous.continuousAt.tendsto.comp hJ
  simp_rw [hK] at HK
  have hMK:M=K j₀:=tendsto_nhds_unique hM HK
  have HE:P u-Q u=K j+I (lam•u-b):=hE G u _ j hG hj
  rw [map_sub,map_smul] at HE
  have HErr:K j₀-I b=K (j₀-j)+(P u-Q u)-lam•I u:=by rw [map_sub,HE];abel
  have hP:‖P u-Q u‖≤2*‖u‖:=by
    refine (norm_sub_le _ _).trans ?_
    rw [LinearIsometry.norm_map,LinearIsometry.norm_map,two_mul]
  have hIu:‖lam•I u‖≤‖u‖:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hlam]
    refine (mul_le_mul_of_nonneg_left (hIB u) hlam.le).trans ?_
    change (T:ℝ)⁻¹*((T:ℝ)*‖u‖)≤_
    rw [←mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]
  rw [hMK,←hI B,HErr]
  have H:‖K (j₀-j)+(P u-Q u)-lam•I u‖≤Real.sqrt (T:ℝ)*‖j₀-j‖+3*‖u‖:=by
    exact (norm_sub_le _ _).trans (by
      have H:=norm_add_le (K (j₀-j)) (P u-Q u)
      linarith only [H,hKB (j₀-j),hP,hIu])
  have hs:0<Real.sqrt (T:ℝ):=Real.sqrt_pos.2 ht
  refine (div_le_div_of_nonneg_right H hs.le).trans ?_
  rw [add_div,mul_comm (Real.sqrt (T:ℝ)),mul_div_cancel_right₀ _ hs.ne',div_eq_mul_inv,Real.sqrt_inv]
  ring_nf
  exact le_rfl
#print axioms lineMarkedEnv_driftTerminalError
end
end ASEP1D
