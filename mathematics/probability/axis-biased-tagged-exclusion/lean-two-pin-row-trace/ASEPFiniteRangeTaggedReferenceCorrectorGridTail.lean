import ASEPActualPalmTaggedCorrectorGridBound
import ASEPFiniteRangeFirstChaosPathTail
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem asepFiniteRangeTaggedReferenceCorrectorGridTail (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i) (q:Fin 4→ℝ)
    (hpos:0<∑i∈D,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity q i≠0):
    ∃a:ℝ,0<a∧∀n:ℕ,∀I:Finset NNReal,∀ε:ℝ,0<ε→
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)
      {ω|∃t∈I,ε*actualPalmCorrectorGridScale n < |asepFiniteRangeCloudEnvObs D ρ hρ hρ1
        (actualPalmTaggedCorrectorCloudAllMass (actualPalmCorrectorGridMass n) ρ q k) ω t| }≤
      ENNReal.ofReal ((I.card:ℝ)*2*Real.exp (ρ*(1-ρ)-a*ε*((n:ℝ)+1))):=by
  let s:=Real.sqrt (ρ*(1-ρ))
  have hs:0<s:=Real.sqrt_pos.mpr (mul_pos hρ (by linarith))
  obtain ⟨B,hB,HB⟩:=actualPalmTaggedCorrectorGridNorm ρ hρ q k hv
  refine ⟨s/B,div_pos hs hB,?_⟩
  intro n I ε hε
  let N:ℝ:=(n:ℝ)+1
  have hN:0<N:=by unfold N;positivity
  let c:=s/(B*N^4)
  have hc:0<c:=by unfold c;positivity
  let f:=actualPalmTaggedCorrectorCloudAllMass (actualPalmCorrectorGridMass n) ρ q k
  have hM: c*(‖f‖+1)≤s:=by
    apply (mul_le_mul_of_nonneg_left (HB n) hc.le).trans_eq
    change c*(B*N^4)=s
    unfold c;field_simp
  have H:=asepFiniteRangeFirstChaosFiniteGridTail D hD ρ hρ hρ1 p hp hpos f (actualPalmTaggedCorrectorFirstChaos _ _ _ _) c hc hM I (ε*actualPalmCorrectorGridScale n)
  apply H.trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h1:c^2*(‖f‖+1)^2≤ρ*(1-ρ):=by
    rw [←mul_pow,←Real.sq_sqrt (mul_nonneg hρ.le (by linarith))]
    exact (sq_le_sq₀ (by positivity) hs.le).mpr hM
  have h2:c*(ε*actualPalmCorrectorGridScale n)=s/B*ε*N:=by
    unfold c actualPalmCorrectorGridScale N
    field_simp
  rw [h2]
  exact sub_le_sub_right h1 _

#print axioms asepFiniteRangeTaggedReferenceCorrectorGridTail
end
end ASEPTwoPin
