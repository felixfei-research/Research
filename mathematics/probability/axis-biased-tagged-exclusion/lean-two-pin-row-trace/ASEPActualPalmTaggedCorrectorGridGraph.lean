import ASEPActualPalmCloudGraphEndpointUnitMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmCorrectorGridMassPositive (n:ℕ):0<actualPalmCorrectorGridMass n:=by unfold actualPalmCorrectorGridMass;positivity

theorem actualPalmCorrectorGridMassLimit:Tendsto actualPalmCorrectorGridMass atTop (nhdsWithin 0 (Ioi 0)):=by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.of_forall actualPalmCorrectorGridMassPositive⟩
  have h:Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  change Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹^10) atTop (𝓝 0)
  simpa using h.pow 10

def actualPalmTaggedCorrectorGridPair (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (n:ℕ):GlobalCloudL2×GlobalCloudL2:=
  (actualPalmTaggedCorrectorCloudAllMass (actualPalmCorrectorGridMass n) ρ p k,
   actualPalmTaggedCorrectorGenerator ρ hρ hρ1 p hp hpos (actualPalmCorrectorGridMass n) k)

theorem actualPalmTaggedCorrectorGridPairClosed (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (n:ℕ):
    actualPalmTaggedCorrectorGridPair ρ hρ hρ1 p hp hpos k n∈(actualPalmCylinderGraph ρ p).topologicalClosure:=
  actualPalmTaggedCorrectorGraphPair ρ hρ hρ1 p hp hpos _ k

theorem actualPalmTaggedCorrectorGridMassDriftVanishes (ρ:ℝ) (hρ:0<ρ) (p:Fin 4→ℝ) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    Tendsto (fun n:ℕ=>(actualPalmCorrectorGridMass n:ℂ) • actualPalmTaggedCorrectorCloudAllMass (actualPalmCorrectorGridMass n) ρ p k) atTop (𝓝 0):=by
  obtain ⟨D,hD,HD⟩:=actualPalmTaggedCorrectorGridNorm ρ hρ p k hv
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h:Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have H:Tendsto (fun n:ℕ=>D*((n:ℝ)+1)⁻¹^6) atTop (𝓝 0):=by simpa using (h.pow 6).const_mul D
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · exact Eventually.of_forall fun _=>norm_nonneg _
  · filter_upwards [] with n
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (actualPalmCorrectorGridMassPositive n)]
    have hN:‖actualPalmTaggedCorrectorCloudAllMass (actualPalmCorrectorGridMass n) ρ p k‖≤D*((n:ℝ)+1)^4:=by linarith [HD n]
    apply (mul_le_mul_of_nonneg_left hN (actualPalmCorrectorGridMassPositive n).le).trans_eq
    unfold actualPalmCorrectorGridMass
    field_simp

theorem actualPalmTaggedCorrectorGridGeneratorStrong (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    Tendsto (fun n=>(actualPalmTaggedCorrectorGridPair ρ hρ hρ1 p hp hpos k n).2) atTop
      (𝓝 (actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv-actualPalmTaggedDriftCloud ρ p k)):=by
  have H:=(actualPalmTaggedResidualLimitStrong ρ hρ hρ1 p hp hpos k hv).comp actualPalmCorrectorGridMassLimit
  have H2:=actualPalmTaggedCorrectorGridMassDriftVanishes ρ hρ p k hv
  have H3: Tendsto (fun n=> (actualPalmCorrectorGridMass n:ℂ) • actualPalmTaggedCorrectorCloudAllMass (actualPalmCorrectorGridMass n) ρ p k+
    actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos (actualPalmCorrectorGridMass n) k-actualPalmTaggedDriftCloud ρ p k) atTop
      (𝓝 (actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv-actualPalmTaggedDriftCloud ρ p k)):=by
    simpa only [zero_add] using (H2.add H).sub (tendsto_const_nhds (x:=actualPalmTaggedDriftCloud ρ p k))
  apply H3.congr'
  filter_upwards [] with n
  have he:=actualPalmTaggedResidualEquation ρ hρ hρ1 p hp hpos (actualPalmCorrectorGridMass n) (actualPalmCorrectorGridMassPositive n) k
  change _=actualPalmTaggedCorrectorGenerator ρ hρ hρ1 p hp hpos (actualPalmCorrectorGridMass n) k
  rw [←he];abel

#print axioms actualPalmCorrectorGridMassPositive
#print axioms actualPalmCorrectorGridMassLimit
#print axioms actualPalmTaggedCorrectorGridPair
#print axioms actualPalmTaggedCorrectorGridPairClosed
#print axioms actualPalmTaggedCorrectorGridMassDriftVanishes
#print axioms actualPalmTaggedCorrectorGridGeneratorStrong
end
end ASEPTwoPin
