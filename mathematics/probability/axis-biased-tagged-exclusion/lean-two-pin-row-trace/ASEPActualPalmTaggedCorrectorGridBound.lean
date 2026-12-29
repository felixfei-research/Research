import ASEPActualPalmFirstChaosPathTail
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

def actualPalmCorrectorGridMass (n:ℕ):ℝ:=((n:ℝ)+1)⁻¹^10

def actualPalmCorrectorGridScale (n:ℕ):ℝ:=((n:ℝ)+1)^5

theorem actualPalmTaggedCorrectorFirstChaos (lam ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2):
    ∀B,B.card≠1→actualPalmTaggedCorrectorCloudAllMass lam ρ p k B=0:=by
  intro B hB
  change actualDegreeOneCloudCoeff (actualPalmTaggedCorrectorAllMass lam ρ p k) B=0
  simp [actualDegreeOneCloudCoeff,hB]

theorem actualPalmTaggedCorrectorGridNorm (ρ:ℝ) (hρ:0<ρ) (p:Fin 4→ℝ) (k:Fin 2)
    (hv:∃i,actualPalmTaggedVelocity p i≠0):
    ∃D:ℝ,0<D∧∀n:ℕ,‖actualPalmTaggedCorrectorCloudAllMass (actualPalmCorrectorGridMass n) ρ p k‖+1≤D*((n:ℝ)+1)^4:=by
  obtain ⟨K,hK,H⟩:=actualPalmTaggedCorrectorCloudQuantitativeMass ρ hρ p k hv
  refine ⟨Real.sqrt K+1,by positivity,?_⟩
  intro n
  let N:ℝ:=(n:ℝ)+1
  have hN:1≤N:=by unfold N;linarith [show 0≤(n:ℝ) by positivity]
  have hNp:0<N:=by linarith
  let r:=N⁻¹^2
  have hr:0<r:=by unfold r;positivity
  have hr1:r≤1:=by unfold r;exact (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hN))
  have he:r^5=actualPalmCorrectorGridMass n:=by unfold r N actualPalmCorrectorGridMass;rw [←pow_mul]
  have h:=H r hr hr1
  rw [he] at h
  have hE:K/r^4=K*N^8:=by unfold r;field_simp
  rw [hE] at h
  have hS:‖actualPalmTaggedCorrectorCloudAllMass (actualPalmCorrectorGridMass n) ρ p k‖≤Real.sqrt K*N^4:=by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hK,←pow_mul]
    exact h
  have hN4:1≤N^4:=one_le_pow₀ hN
  change _≤(Real.sqrt K+1)*N^4
  linarith

theorem actualPalmTaggedCorrectorGridTail (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    ∃a:ℝ,0<a∧∀n:ℕ,∀I:Finset NNReal,∀ε:ℝ,0<ε→
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)
      {ω|∃t∈I,ε*actualPalmCorrectorGridScale n < |actualPalmCloudEnvObs ρ hρ hρ1
        (actualPalmTaggedCorrectorCloudAllMass (actualPalmCorrectorGridMass n) ρ p k) ω t| }≤
      ENNReal.ofReal ((I.card:ℝ)*2*Real.exp (ρ*(1-ρ)-a*ε*((n:ℝ)+1))):=by
  let s:=Real.sqrt (ρ*(1-ρ))
  have hs:0<s:=Real.sqrt_pos.mpr (mul_pos hρ (by linarith))
  obtain ⟨D,hD,HD⟩:=actualPalmTaggedCorrectorGridNorm ρ hρ p k hv
  refine ⟨s/D,div_pos hs hD,?_⟩
  intro n I ε hε
  let N:ℝ:=(n:ℝ)+1
  have hN:0<N:=by unfold N;positivity
  let c:=s/(D*N^4)
  have hc:0<c:=by unfold c;positivity
  let f:=actualPalmTaggedCorrectorCloudAllMass (actualPalmCorrectorGridMass n) ρ p k
  have hM: c*(‖f‖+1)≤s:=by
    apply (mul_le_mul_of_nonneg_left (HD n) hc.le).trans_eq
    change c*(D*N^4)=s
    unfold c;field_simp
  have H:=actualPalmFirstChaosFiniteGridTail ρ hρ hρ1 p hp hpos f (actualPalmTaggedCorrectorFirstChaos _ _ _ _) c hc hM I (ε*actualPalmCorrectorGridScale n)
  apply H.trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h1:c^2*(‖f‖+1)^2≤ρ*(1-ρ):=by
    rw [←mul_pow,←Real.sq_sqrt (mul_nonneg hρ.le (by linarith))]
    exact (sq_le_sq₀ (by positivity) hs.le).mpr hM
  have h2:c*(ε*actualPalmCorrectorGridScale n)=s/D*ε*N:=by
    unfold c actualPalmCorrectorGridScale N
    field_simp
  rw [h2]
  exact sub_le_sub_right h1 _

#print axioms actualPalmCorrectorGridMass
#print axioms actualPalmCorrectorGridScale
#print axioms actualPalmTaggedCorrectorFirstChaos
#print axioms actualPalmTaggedCorrectorGridNorm
#print axioms actualPalmTaggedCorrectorGridTail
end
end ASEPTwoPin
