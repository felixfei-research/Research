import ASEPActualPalmTaggedCorrectorGridNegligible
import ASEPFiniteRangeTaggedReferenceCorrectorGridTail
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem asepFiniteRangeTaggedReferenceCorrectorGridNegligible (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i) (q:Fin 4→ℝ)
    (hpos:0<∑i∈D,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity q i≠0) (ε:ℝ) (hε:0<ε):
    Tendsto (fun n:ℕ=>(asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)
      {ω|∃t∈actualPalmCorrectorIntegerGrid n,ε*actualPalmCorrectorGridScale n < |asepFiniteRangeCloudEnvObs D ρ hρ hρ1
        (actualPalmTaggedCorrectorCloudAllMass (actualPalmCorrectorGridMass n) ρ q k) ω t| }) atTop (𝓝 0):=by
  obtain ⟨a,ha,H⟩:=asepFiniteRangeTaggedReferenceCorrectorGridTail D hD ρ hρ hρ1 p hp q hpos k hv
  let b:=a*ε
  have hb:0<b:=mul_pos ha hε
  let K:=4*Real.exp (ρ*(1-ρ))*((Nat.factorial 11):ℝ)/b^11
  have hK:0≤K:=by unfold K;positivity
  have H' (n:ℕ):((actualPalmCorrectorIntegerGrid n).card:ℝ)*2*Real.exp (ρ*(1-ρ)-b*((n:ℝ)+1))≤K/((n:ℝ)+1):=by
    let N:ℝ:=(n:ℝ)+1
    have hN:1≤N:=by unfold N;linarith [show 0≤(n:ℝ) by positivity]
    have hNp:0<N:=by linarith
    have hn:(actualPalmCorrectorIntegerGrid n).card≤(n+1)^10+1:=actualPalmCorrectorIntegerGridCard n
    have hcard:((actualPalmCorrectorIntegerGrid n).card:ℝ)≤2*N^10:=by
      have hh:((actualPalmCorrectorIntegerGrid n).card:ℝ)≤N^10+1:=by unfold N;exact_mod_cast hn
      linarith [one_le_pow₀ hN (n:=10)]
    have hExp:=Real.pow_div_factorial_le_exp (b*N) (by positivity) 11
    have hExp':Real.exp (-b*N)≤((Nat.factorial 11):ℝ)/(b*N)^11:=by
      rw [show -b*N=-(b*N) by ring,Real.exp_neg,←one_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      apply (div_le_iff₀ (by positivity:0<((Nat.factorial 11):ℝ))).mp at hExp
      simpa only [one_mul,mul_comm] using hExp
    change _≤K/N
    rw [sub_eq_add_neg,Real.exp_add]
    calc
      _≤2*N^10*2*(Real.exp (ρ*(1-ρ))*(((Nat.factorial 11):ℝ)/(b*N)^11)):=by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hcard (by norm_num)) _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (by simpa only [neg_mul] using hExp') (Real.exp_pos _).le
      _=K/N:=by unfold K;field_simp;ring
  have hlim:Tendsto (fun n:ℕ=>ENNReal.ofReal (K/((n:ℝ)+1))) atTop (𝓝 0):=by
    have h:=tendsto_one_div_add_atTop_nhds_zero_nat.const_mul K
    simp only [mul_zero] at h
    have hh:Tendsto (fun n:ℕ=>K/((n:ℝ)+1)) atTop (𝓝 0):=by simpa only [mul_one_div] using h
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun _=>zero_le _
  · exact Eventually.of_forall fun n=>(H n (actualPalmCorrectorIntegerGrid n) ε hε).trans (ENNReal.ofReal_le_ofReal (H' n))

#print axioms asepFiniteRangeTaggedReferenceCorrectorGridNegligible
end
end ASEPTwoPin
