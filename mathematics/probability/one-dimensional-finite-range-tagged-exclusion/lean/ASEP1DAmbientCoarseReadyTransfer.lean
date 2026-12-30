import ASEP1DAmbientMeshReadyTransfer
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem ambientCoarseReady_transfer (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (Q:ℕ) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (G:Set (ℤ→Bool)) (hG:MeasurableSet G) (T h:NNReal) (hh:0<h)
    (hsmall:anchorReadyGeneratorBound S p Q L*(h:ℝ)≤1/2) (n:ℕ)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) B):
    (1/2:ℝ)*(∫ω in B,anchorReadyIndicator Q (actualAmbientOrderEnvAdapted S (ambientMeshStopTime S G T n ω) ω) ∂pathLaw S ρ hρ hρ1 p hp)≤
      ∑k∈Finset.range (⌈(T:ℝ)/(h:ℝ)⌉₊+1),∫ω in B,anchorReadyIndicator Q (actualAmbientOrderEnvAdapted S ((k:NNReal)*h) ω) ∂pathLaw S ρ hρ hρ1 p hp:=by
  let τ:=rankMeshTime 0 (rankMeshWidth 0 T n)
  let v:=fun k:ℕ=>(k:NNReal)*h
  let c:=fun i:ℕ=>⌈(τ i:ℝ)/(h:ℝ)⌉₊
  let M:=⌈(T:ℝ)/(h:ℝ)⌉₊
  have hh0:0<(h:ℝ):=by exact_mod_cast hh
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have hτT:τ (n+1)=T:=rankMeshTime_end 0 T (zero_le _) n
  have hc:∀i≤n+1,c i≤M:=by
    intro i hi
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_right _ hh0.le
    exact NNReal.coe_le_coe.mpr ((hτ hi).trans_eq hτT)
  have hv:∀i≤n+1,τ i≤v (c i):=by
    intro i hi
    have H:=Nat.le_ceil ((τ i:ℝ)/(h:ℝ))
    apply NNReal.coe_le_coe.mp
    simp only [v,NNReal.coe_mul,NNReal.coe_natCast]
    exact (div_le_iff₀ hh0).mp H
  have hBnd:0≤anchorReadyGeneratorBound S p Q L:=by unfold anchorReadyGeneratorBound;positivity
  have htime:∀i≤n+1,anchorReadyGeneratorBound S p Q L*((v (c i):ℝ)-(τ i:ℝ))≤1/2:=by
    intro i hi
    have H:=Nat.ceil_lt_add_one (div_nonneg (NNReal.coe_nonneg (τ i)) hh0.le)
    have H':(c i:ℝ)*(h:ℝ)<(τ i:ℝ)+(h:ℝ):=by
      have E:=mul_lt_mul_of_pos_right H hh0
      rw [add_mul,div_mul_cancel₀ _ hh0.ne',one_mul] at E
      exact E
    have E:(v (c i):ℝ)-(τ i:ℝ)≤(h:ℝ):=by simp only [v,NNReal.coe_mul,NNReal.coe_natCast];linarith
    exact (mul_le_mul_of_nonneg_left E hBnd).trans hsmall
  exact ambientMeshReady_transfer S hS ρ hρ hρ1 p hp hpos Q L hL hZ G hG T n M B hB v c hc hv htime
#print axioms ambientCoarseReady_transfer
end
end ASEP1D
