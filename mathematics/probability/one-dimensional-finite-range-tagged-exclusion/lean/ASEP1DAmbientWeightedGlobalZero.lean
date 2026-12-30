import ASEP1DAmbientWeightedShortZero
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem ambientWeightedMean_globalZero (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (s t:NNReal) (hst:s≤t)
    (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hg:@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) g) (K:ℝ) (hK:0≤K) (hgK:∀a,|g a|≤K)
    (hs:∀m:ℕ,∀F:(ℤ→Bool)→ℝ,orderPhysicalSupport (ambientRadius L m) F→Measurable F→∀C:ℝ,(∀η,|F η|≤C)→ ambientWeightedMean S ρ hρ hρ1 p hp g F s=0):
    ∀m:ℕ,∀F:(ℤ→Bool)→ℝ,orderPhysicalSupport (ambientRadius L m) F→Measurable F→∀C:ℝ,(∀η,|F η|≤C)→ ambientWeightedMean S ρ hρ hρ1 p hp g F t=0:=by
  let B:=ambientTaylorRate S p L
  have hB:0<B:=ambientTaylorRate_pos S p hpos L hL
  obtain ⟨n,hn⟩:=(rankMeshWidth_small s t hst (1/(2*B)) (by positivity)).exists
  let d:=rankMeshWidth s t n
  let τ:=rankMeshTime s d
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have he:τ (n+1)=t:=rankMeshTime_end s t hst n
  have h0:τ 0=s:=by simp [τ,rankMeshTime]
  have hsmall:B*(d:ℝ)≤1/2:=by
    have H:2*B*(d:ℝ)<1:=by
      have H:(d:ℝ)*(2*B)<1:=(lt_div_iff₀ (by positivity:0<2*B)).mp hn
      linarith
    linarith
  have H(k:ℕ):∀m:ℕ,∀F:(ℤ→Bool)→ℝ,orderPhysicalSupport (ambientRadius L m) F→Measurable F→∀C:ℝ,(∀η,|F η|≤C)→ ambientWeightedMean S ρ hρ hρ1 p hp g F (τ k)=0:=by
    induction k with
    | zero=>rw [h0];exact hs
    | succ k ih=>
      intro m F hF hM C hC
      have hg':@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) (τ k)) g:=hg.mono (asepFiniteRangeMarkedNaturalPastMono _ (h0 ▸ hτ (Nat.zero_le k)))
      apply ambientWeightedMean_shortZero S hS ρ hρ hρ1 p hp hpos L hL hZ (τ k) (τ (k+1)) (hτ (Nat.le_succ k)) g hg' K hK hgK ih _ m F hF hM C hC
      have H:(τ (k+1):ℝ)-(τ k:ℝ)=d:=by unfold τ;rw [rankMeshTime_succ,NNReal.coe_add,add_sub_cancel_left]
      rw [H];exact hsmall
  rw [←he];exact H (n+1)
#print axioms ambientWeightedMean_globalZero
end
end ASEP1D
