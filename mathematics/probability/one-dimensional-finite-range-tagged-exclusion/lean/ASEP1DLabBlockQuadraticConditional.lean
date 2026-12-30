import ASEP1DLabBlockPairExchange
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000

theorem labBlockQuadratic_conditional (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ) (i j:ℤ)
    (hi:i∈V) (hj:j∈V) (hij:i≠j) (hV:2≤V.card)
    (G:ℝ→ℝ) (hG:Measurable G) (K:ℝ) (hK:0≤K) (hGB:∀u,|G u|≤K):
    (∫η,G (labBlockCountReal V η)*labCenteredOcc ρ η i*labCenteredOcc ρ η j ∂palmMeasure ρ hρ hρ1)=
      ∫η,G (labBlockCountReal V η)*labBlockQuadraticAverage ρ V η ∂palmMeasure ρ hρ hρ1:=by
  let μ:=palmMeasure ρ hρ hρ1
  let N:ℝ:=V.card
  have hN:2≤N:=by unfold N;exact_mod_cast hV
  have hN0:N≠0:=by linarith
  have hN1:N-1≠0:=by linarith
  let A:=∫η,G (labBlockCountReal V η)*labCenteredOcc ρ η i*labCenteredOcc ρ η j ∂μ
  let E:=fun (x y:ℤ) (η:ℤ→Bool)=>G (labBlockCountReal V η)*labCenteredOcc ρ η x*labCenteredOcc ρ η y
  have hE(x y:ℤ):Integrable (E x y) μ:=labBlockPairWeighted_integrable ρ hρ hρ1 V x y G hG K hK hGB
  have he(x y:ℤ)(hx:x∈V)(hy:y∈V.erase x):(∫η,E x y η ∂μ)=A:=by
    have h:=Finset.mem_erase.mp hy
    exact labBlockPairExchange ρ hρ hρ1 V x y i j hx h.2 hi hj (Ne.symm h.1) hij G hG
  have hsum:(∫η,∑x∈V,∑y∈V.erase x,E x y η ∂μ)=N*(N-1)*A:=by
    rw [integral_finset_sum V (fun x hx=>integrable_finset_sum _ (fun y hy=>hE x y))]
    have H(x:ℤ)(hx:x∈V):(∫η,∑y∈V.erase x,E x y η ∂μ)=(N-1)*A:=by
      rw [integral_finset_sum _ (fun y hy=>hE x y),Finset.sum_congr rfl (fun y hy=>he x y hx hy),Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hx,Nat.cast_sub (by omega)]
      simp [N]
    rw [Finset.sum_congr rfl H,Finset.sum_const,nsmul_eq_mul]
    ring
  have hf:(fun η=>G (labBlockCountReal V η)*labBlockQuadraticAverage ρ V η)=
      (fun η=>(∑x∈V,∑y∈V.erase x,E x y η)/(N*(N-1))):=by
    funext η
    unfold labBlockQuadraticAverage N
    rw [←mul_div_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    unfold E
    ring
  change A=∫η,G (labBlockCountReal V η)*labBlockQuadraticAverage ρ V η ∂μ
  rw [hf,integral_div,hsum]
  field_simp
#print axioms labBlockQuadratic_conditional
end
end ASEP1D
