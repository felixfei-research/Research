import ASEP1DActualPhysicalJointCharacteristic
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem actualPhysical_jointAllIncrements (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0):
    ∃σ:ℝ,0≤σ∧∀M:ℕ,∀k:ℕ→ℝ,∀w:ℕ→NNReal,
      let T:=fun i=>∑j∈Finset.range i,w j
      Tendsto (fun n:ℕ=>∫ω,asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range M,k i*
        (actualPhysicalCentered S ρ p ω (((n^2:ℕ):NNReal)*T (i+1))-actualPhysicalCentered S ρ p ω (((n^2:ℕ):NNReal)*T i))))∂pathLaw S ρ hρ hρ1 p hp)
      atTop (𝓝 (Real.exp (-(∑i∈Finset.range M,(w i:ℝ)*(k i)^2*(σ+ρ*(1-ρ)*|taggedVelocity S ρ p-heightCharacteristic S ρ p|))/2):ℂ)):=by
  obtain ⟨σ,hσ,H⟩:=actualPhysical_jointCharacteristic ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm
  refine ⟨σ,hσ,?_⟩
  intro M k w T
  obtain ⟨K,hK⟩:=exists_nat_gt (max (∑i∈Finset.range M,(w i:ℝ)) 1)
  have hK1:(1:ℝ)≤K:=(le_max_right _ _).trans hK.le
  have hK0:(0:ℝ)<K:=by linarith
  have hKN:0<K:=by exact_mod_cast hK0
  have hKN':(0:NNReal)<K:=by exact_mod_cast hKN
  let w':=fun i:ℕ=>if i<M then w i/(K:NNReal)^2 else 0
  let k':=fun i:ℕ=>(K:ℝ)*k i
  let T':=fun i:ℕ=>∑j∈Finset.range i,w' j
  have hw':∀i,w' i≤1:=by
    intro i
    unfold w'
    split_ifs with hi
    · apply (div_le_iff₀ (by positivity:0<(K:NNReal)^2)).mpr
      rw [one_mul]
      have h:(w i:ℝ)≤K:=(Finset.single_le_sum (fun j _=>NNReal.coe_nonneg (w j)) (Finset.mem_range.mpr hi)).trans ((le_max_left _ _).trans hK.le)
      have hh:(K:ℝ)≤(K:ℝ)^2:=by simpa using pow_le_pow_right₀ hK1 (show 1≤2 by decide)
      exact_mod_cast h.trans hh
    · exact zero_le _
  have hT'(i:ℕ)(hi:i≤M):T' i=T i/(K:NNReal)^2:=by
    unfold T' T w'
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_pos (by have H:=Finset.mem_range.mp hj;omega)]
  have hsub:Tendsto (fun n:ℕ=>n*K) atTop atTop:=by
    apply tendsto_atTop_mono' _ _ tendsto_id
    exact Eventually.of_forall fun n=>by simpa using Nat.mul_le_mul_left n (show 1≤K by omega)
  have J:=(H M k' w' hw').comp hsub
  have hTime(n i:ℕ)(hi:i≤M):(((n*K)^2:ℕ):NNReal)*T' i=((n^2:ℕ):NNReal)*T i:=by
    rw [hT' i hi]
    push_cast
    field_simp [hKN'.ne']
  have hSum(n:ℕ)(ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    ((n*K:ℕ):ℝ)⁻¹*(∑i∈Finset.range M,k' i*(actualPhysicalCentered S ρ p ω ((((n*K)^2:ℕ):NNReal)*T' (i+1))-actualPhysicalCentered S ρ p ω ((((n*K)^2:ℕ):NNReal)*T' i)))=
    (n:ℝ)⁻¹*(∑i∈Finset.range M,k i*(actualPhysicalCentered S ρ p ω (((n^2:ℕ):NNReal)*T (i+1))-actualPhysicalCentered S ρ p ω (((n^2:ℕ):NNReal)*T i))) :=by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hh:=Finset.mem_range.mp hi
    rw [hTime n (i+1) (by omega),hTime n i hh.le]
    unfold k'
    push_cast
    have hScalar (d r:ℝ):((n:ℝ)*(K:ℝ))⁻¹*((K:ℝ)*d*r)=(n:ℝ)⁻¹*(d*r):=by
      rw [mul_inv_rev]
      calc
        _=(K:ℝ)⁻¹*(K:ℝ)*((n:ℝ)⁻¹*(d*r)):=by ring
        _=_:=by rw [inv_mul_cancel₀ hK0.ne',one_mul]
    exact hScalar (k i) _
  have hVar:(∑i∈Finset.range M,(w' i:ℝ)*(k' i)^2*(σ+ρ*(1-ρ)*|taggedVelocity S ρ p-heightCharacteristic S ρ p|))=
      ∑i∈Finset.range M,(w i:ℝ)*(k i)^2*(σ+ρ*(1-ρ)*|taggedVelocity S ρ p-heightCharacteristic S ρ p|):=by
    apply Finset.sum_congr rfl
    intro i hi
    unfold w' k'
    rw [if_pos (Finset.mem_range.mp hi)]
    push_cast
    field_simp [hK0.ne']
  change Tendsto (fun n:ℕ=>∫ω,asepCharacteristicPhase (((n*K:ℕ):ℝ)⁻¹*(∑i∈Finset.range M,k' i*(actualPhysicalCentered S ρ p ω ((((n*K)^2:ℕ):NNReal)*T' (i+1))-actualPhysicalCentered S ρ p ω ((((n*K)^2:ℕ):NNReal)*T' i))))∂pathLaw S ρ hρ hρ1 p hp) atTop
      (𝓝 (Real.exp (-(∑i∈Finset.range M,(w' i:ℝ)*(k' i)^2*(σ+ρ*(1-ρ)*|taggedVelocity S ρ p-heightCharacteristic S ρ p|))/2):ℂ)) at J
  simpa only [hSum,hVar] using J
#print axioms actualPhysical_jointAllIncrements
end
end ASEP1D
