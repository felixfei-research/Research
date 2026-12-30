import ASEP1DMarkedEnvDriftTerminalError
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem lineMarkedEnv_driftTerminalLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (B:LineCylinderSpace) (j₀:LineJumpL2 ρ hρ hρ1 S) (F:ℕ→LineCylinderSpace)
    (hJ:Tendsto (fun n=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j₀))
    (M:NNReal→LinePathL2 S ρ hρ hρ1 p hp)
    (hM:∀T,Tendsto (fun n=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ (F n) T) atTop (𝓝 (M T)))
    (U:Set.Ioi (0:ℝ)→LineL2 ρ hρ hρ1) (J:Set.Ioi (0:ℝ)→LineJumpL2 ρ hρ hρ1 S)
    (hG:∀s:Set.Ioi (0:ℝ),∃G:ℕ→LineCylinderSpace,
      Tendsto (fun k=>(lineCylinderToLp ρ hρ hρ1 (G k),lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS p hp L hL hZ (G k)))) atTop
        (𝓝 (U s,(s:ℝ)•U s-lineCylinderToLp ρ hρ hρ1 B))∧
      Tendsto (fun k=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (G k)) atTop (𝓝 (J s)))
    (hMass:Tendsto (fun s:Set.Ioi (0:ℝ)=>Real.sqrt (s:ℝ)*‖U s‖) (Filter.comap Subtype.val (𝓝 (0:ℝ))) (𝓝 0))
    (hStrong:Tendsto J (Filter.comap Subtype.val (𝓝 (0:ℝ))) (𝓝 j₀)):
    Tendsto (fun T:NNReal=>‖M T-lineCylinderIntegralL2 true S ρ hρ hρ1 p hp B T‖/Real.sqrt (T:ℝ)) atTop (𝓝 0):=by
  let s:=fun T:NNReal=>(⟨((max 1 T:NNReal):ℝ)⁻¹,inv_pos.mpr (by exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_max_left 1 T)))⟩:Set.Ioi (0:ℝ))
  have hRate:Tendsto (fun T:NNReal=>(s T:ℝ)) atTop (𝓝 0):=by
    have hMax:Tendsto (fun T:NNReal=>((max 1 T:NNReal):ℝ)) atTop atTop:=by
      apply tendsto_atTop.2
      intro a
      filter_upwards [(tendsto_atTop.1 (NNReal.tendsto_coe_atTop.mpr (tendsto_id : Tendsto (fun x:NNReal=>x) atTop atTop))) a] with T hT
      exact hT.trans (by exact_mod_cast le_max_right 1 T)
    exact tendsto_inv_atTop_zero.comp hMax
  have hs:Tendsto s atTop (Filter.comap Subtype.val (𝓝 (0:ℝ))):=tendsto_comap_iff.mpr hRate
  have hM' := hMass.comp hs
  have hJ' := ((tendsto_const_nhds (x:=j₀)).sub (hStrong.comp hs)).norm
  have hLim:Tendsto (fun T:NNReal=>‖j₀-J (s T)‖+3*(Real.sqrt (s T:ℝ)*‖U (s T)‖)) atTop (𝓝 0):=by simpa using hJ'.add ((tendsto_const_nhds (x:=(3:ℝ))).mul hM')
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim (Eventually.of_forall fun T=>by positivity)
  filter_upwards [eventually_ge_atTop (1:NNReal)] with T hT
  have ht:0<T:=lt_of_lt_of_le zero_lt_one hT
  have he:(s T:ℝ)=(T:ℝ)⁻¹:=by unfold s;simp [max_eq_right hT]
  obtain ⟨G,hGF,hGJ⟩:=hG (s T)
  rw [he] at hGF
  have H:=lineMarkedEnv_driftTerminalError ρ hρ hρ1 S hS p hp hpos L hL hZ B j₀ F hJ T ht (M T) (hM T) (U (s T)) (J (s T)) G hGF hGJ
  simpa only [he] using H
#print axioms lineMarkedEnv_driftTerminalLimit
end
end ASEP1D
