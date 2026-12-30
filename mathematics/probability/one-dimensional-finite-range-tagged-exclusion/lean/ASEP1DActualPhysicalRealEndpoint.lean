import ASEP1DActualRankRealEndpoint
import ASEP1DActualInitialRayRealEndpoint
import ASEP1DPhysicalTerminalL2Data
import ASEPGenericRealScaleEndpointMartingale
import ASEPGenericRealScaledEndpointL1
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 5000000
theorem actualPhysical_realEndpointL1 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0) (t:NNReal):
    Tendsto (fun r:ℝ=>∫z,|r⁻¹*actualPhysicalCentered S ρ p z ((r^2).toNNReal*t)-(⌊r⌋₊:ℝ)⁻¹*actualPhysicalCentered S ρ p z (((⌊r⌋₊^2:ℕ):NNReal)*t)|∂pathLaw S ρ hρ hρ1 p hp) atTop (𝓝 0):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let a:=taggedVelocity S ρ p-heightCharacteristic S ρ p
  let F:=fun t z=>actualPhysicalCentered S ρ p z t
  let M:=fun t z=>actualRankInitialProxy S ρ a z t
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  obtain ⟨hF,hM,h0,hLimit⟩:=actualPhysicalTerminalL2Data ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm
  let R:=fun r:ℝ=>(r^2).toNNReal*t
  let N:=fun r:ℝ=>((⌊r⌋₊^2:ℕ):NNReal)*t
  let A:=fun r z=>r⁻¹*(F (R r) z-M (R r) z)
  let B:=fun r z=>r⁻¹*M (R r) z-(⌊r⌋₊:ℝ)⁻¹*M (N r) z
  let C:=fun r z=>(⌊r⌋₊:ℝ)⁻¹*(F (N r) z-M (N r) z)
  let D:=fun r z=>r⁻¹*F (R r) z-(⌊r⌋₊:ℝ)⁻¹*F (N r) z
  have hA:Tendsto (fun r=>∫z,|A r z| ∂μ) atTop (𝓝 0):=asepGenericRealScaledEndpointL1 μ F M hF hM h0 hLimit t
  have hB:Tendsto (fun r=>∫z,|B r z| ∂μ) atTop (𝓝 0):=by
    let G:=fun t z=>(actualOrderRank S z t:ℝ)
    let I:=fun t z=>initialRaySum ρ (envAt S z 0) (decide (0≤a)) (initialRayClock a t)
    let Dg:=fun r z=>r⁻¹*G (R r) z-(⌊r⌋₊:ℝ)⁻¹*G (N r) z
    let Di:=fun r z=>r⁻¹*I (R r) z-(⌊r⌋₊:ℝ)⁻¹*I (N r) z
    have hG(t:NNReal):MemLp (G t) 2 μ:=actualRank_memLp S hS ρ hρ hρ1 p hp hpos t
    have hI(t:NNReal):MemLp (I t) 2 μ:=(actualInitialRay_memLpFourth S hS ρ hρ hρ1 p hp a t).1.mono_exponent (by norm_num)
    have hg:Tendsto (fun r=>∫z,|Dg r z|∂μ) atTop (𝓝 0):=actualRank_realEndpointL1 ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm t
    have hi:Tendsto (fun r=>∫z,|Di r z|∂μ) atTop (𝓝 0):=actualInitialRay_realEndpointL1 S hS ρ hρ hρ1 p hp a t
    apply squeeze_zero (fun _=>integral_nonneg fun _=>abs_nonneg _) _ (show Tendsto (fun r=>(∫z,|Dg r z|∂μ)+(∫z,|Di r z|∂μ)) atTop (𝓝 0) by simpa using hg.add hi)
    intro r
    have hgI:Integrable (fun z=>|Dg r z|) μ:=(((hG _).const_mul _).sub ((hG _).const_mul _)).integrable (by norm_num) |>.abs
    have hiI:Integrable (fun z=>|Di r z|) μ:=(((hI _).const_mul _).sub ((hI _).const_mul _)).integrable (by norm_num) |>.abs
    rw [←integral_add hgI hiI]
    apply integral_mono ((((hM _).const_mul _).sub ((hM _).const_mul _)).integrable (by norm_num)).abs (hgI.add hiI)
    intro z
    have he:B r z=Dg r z+Di r z:=by unfold B Dg Di M G I actualRankInitialProxy;ring
    change |B r z|≤|Dg r z|+|Di r z|
    rw [he];exact abs_add_le _ _
  have hC: Tendsto (fun r=>∫z,|C r z| ∂μ) atTop (𝓝 0):=
    (asepGenericScaledEndpointL1 μ F M hF hM h0 hLimit t).comp (tendsto_nat_floor_atTop)
  have hI(r:ℝ):Integrable (fun z=>|D r z|) μ:=(((hF _).const_mul _).sub ((hF _).const_mul _)).integrable (by norm_num) |>.abs
  have hAI(r:ℝ):Integrable (fun z=>|A r z|) μ:=(((hF _).sub (hM _)).const_mul _).integrable (by norm_num) |>.abs
  have hBI(r:ℝ):Integrable (fun z=>|B r z|) μ:=(((hM _).const_mul _).sub ((hM _).const_mul _)).integrable (by norm_num) |>.abs
  have hCI(r:ℝ):Integrable (fun z=>|C r z|) μ:=(((hF _).sub (hM _)).const_mul _).integrable (by norm_num) |>.abs
  apply squeeze_zero (fun _=>integral_nonneg fun _=>abs_nonneg _) _ (show Tendsto (fun r=> (∫z,|A r z| ∂μ)+(∫z,|B r z| ∂μ)+(∫z,|C r z| ∂μ)) atTop (𝓝 0) by simpa only [add_zero] using (hA.add hB).add hC)
  intro r
  change (∫z,|D r z| ∂μ)≤_
  calc
    _≤∫z,|A r z|+|B r z|+|C r z| ∂μ:=by
      apply integral_mono (hI r) (((hAI r).add (hBI r)).add (hCI r))
      intro z
      change |D r z|≤|A r z|+|B r z|+|C r z|
      have H:D r z=A r z+B r z-C r z:=by unfold D A B C;ring
      rw [H]
      exact (abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _=_:=by
      have H:=integral_add ((hAI r).add (hBI r)) (hCI r)
      simp only [Pi.add_apply] at H
      rw [H,integral_add (hAI r) (hBI r)]
#print axioms actualPhysical_realEndpointL1
end
end ASEP1D
