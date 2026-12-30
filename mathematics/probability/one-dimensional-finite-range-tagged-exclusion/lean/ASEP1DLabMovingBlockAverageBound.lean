import ASEP1DLabParticleMovingEnvelope
import ASEP1DLabGeneratingBlockActualDual
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem particleLab_movingWeightedBlockAverage (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (T:NNReal) (V:Finset ℤ) (W:ℤ→Finset ℤ) (w:ℝ→ℤ→ℝ) (n M:ℕ) (hn:2≤n)
    (hW:∀x∈V,n≤(W x).card) (hM:∀x∈V,(V.filter (fun y=>¬Disjoint (W x) (W y))).card≤M)
    (G:ℝ→(ℤ→Bool)→ℝ) (hG:∀v η,G v η=(labWeightedBlockAverage ρ hρ hρ1 V W (w v)).1 η)
    (hGM:Measurable (Function.uncurry G)) (C B:ℝ) (hC:∀v η,|G v η|≤C)
    (hw:∀v,∑x∈V,(w v x)^2≤B):
    let E:=fun a=>(T:ℝ)*(∫v in (0:ℝ)..(T:ℝ),G v (actualLabOccupation S a v.toNNReal)^2)
    (∀a (t:NNReal),t≤T→(∫v in (0:ℝ)..(t:ℝ),G v (actualLabOccupation S a v.toNNReal))^2≤E a) ∧
    ρ*(∫a,E a∂pathLaw S ρ hρ hρ1 p hp)≤(T:ℝ)^2*((2*(ρ*(1-ρ))^2/((n:ℝ)*((n:ℝ)-1)))*(M:ℝ)*B):=by
  dsimp only
  constructor
  · intro a t ht
    apply bounded_movingIntegral_envelope T _ _ C _ t ht
    · exact hGM.comp (measurable_id.prodMk ((actualLabOccupation_jointMeasurable S).comp (measurable_const.prodMk (show Measurable Real.toNNReal by fun_prop))))
    · exact fun v=>hC v _
  · let K:=2*(ρ*(1-ρ))^2/((n:ℝ)*((n:ℝ)-1))*(M:ℝ)
    have hN:(2:ℝ)≤n:=by exact_mod_cast hn
    have hK:0≤K:=by unfold K;exact mul_nonneg (div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))) (by positivity)
    have hA:∀v,∫η,G v η^2 ∂palmMeasure ρ hρ hρ1≤K*B:=by
      intro v
      simp_rw [hG v,←lineCylinderLp_normSq]
      have H:=labWeightedBlockAverage_variance ρ hρ hρ1 V W (w v) n M hn hW hM
      exact H.trans (mul_le_mul_of_nonneg_left (hw v) hK)
    have H:=particleLab_movingSqBound S hS hSym ρ hρ hρ1 p hp hpos T G hGM C (K*B) hC hA
    rw [integral_const_mul,←mul_assoc,mul_comm ρ (T:ℝ),mul_assoc]
    calc
      _≤(T:ℝ)*((T:ℝ)*(K*B)):=mul_le_mul_of_nonneg_left H (NNReal.coe_nonneg T)
      _=_:=by unfold K;ring
#print axioms particleLab_movingWeightedBlockAverage
end
end ASEP1D
