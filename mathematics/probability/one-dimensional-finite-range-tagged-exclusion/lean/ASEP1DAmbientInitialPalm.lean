import ASEP1DAmbientRateMeasurable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem orderReroot_zero (η:ℤ→Bool):orderReroot η 0=η:=by
  funext x
  unfold orderReroot
  rw [orderPosition_zero,zero_add,palmOccupation,if_neg (unsqueeze_nonzero x),squeeze_unsqueeze]
theorem actualAmbientOrderEnv_initialAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,actualAmbientOrderEnvAdapted S 0 a=envAt S a 0:=by
  filter_upwards [actualAmbientOrderEnvAdapted_exactAllAE S hS ρ hρ hρ1 p hp,actualOrderRank_initial S ρ hρ hρ1 p hp] with a ha hr
  rw [ha 0,actualAmbientOrderEnv,hr,neg_zero,orderReroot_zero]
theorem actualAmbientOrderEnvAdapted_initialLaw (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    Measure.map (actualAmbientOrderEnvAdapted S 0) (pathLaw S ρ hρ hρ1 p hp)=palmMeasure ρ hρ hρ1:=by
  rw [Measure.map_congr (actualAmbientOrderEnv_initialAE S hS ρ hρ hρ1 p hp),envAt_stationary S hS ρ hρ hρ1 p hp 0]
theorem lineCylinderSupport_physical (V:Finset ℤ) (A:Set (ℤ→Bool)) (hA:∀η ξ:ℤ→Bool,(∀x∈V,η x=ξ x)→(η∈A↔ξ∈A)):
    ∃m:ℕ,∀L:ℤ,1≤L → orderPhysicalSupport (2*L*m) ((Set.indicator A fun _=>(1:ℝ))) :=by
  let m:=(∑x∈V,(unsqueeze x).natAbs)+1
  refine ⟨m,fun L hL η ξ h=>?_⟩
  have he:∀x∈V,η x=ξ x:=by
    intro x hx
    have hbound:(unsqueeze x).natAbs≤m:=by
      unfold m
      exact (Finset.single_le_sum (f:=fun x:ℤ=>(unsqueeze x).natAbs) (fun _ _=>Nat.zero_le _) hx).trans (Nat.le_succ _)
    have H:|unsqueeze x|≤(m:ℤ):=by rw [←Int.natCast_natAbs];exact_mod_cast hbound
    have H':|unsqueeze x|≤2*L*m:=by nlinarith [Int.natCast_nonneg m]
    have hh:=h (unsqueeze x) H'
    simpa [palmOccupation,unsqueeze_nonzero,squeeze_unsqueeze] using hh
  have hh:=hA η ξ he
  by_cases hη:η∈A
  · rw [Set.indicator_of_mem hη,Set.indicator_of_mem (hh.mp hη)]
  · rw [Set.indicator_of_notMem hη,Set.indicator_of_notMem (fun H=>hη (hh.mpr H))]
#print axioms orderReroot_zero
#print axioms actualAmbientOrderEnv_initialAE
#print axioms actualAmbientOrderEnvAdapted_initialLaw
#print axioms lineCylinderSupport_physical
end
end ASEP1D
