import ASEP1DGenericMarkedPieceMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
def labFieldPieceMartingale (S D:Finset ℤ) (p:ℤ→ℝ) (q:ℕ→ℤ→ℤ→ℝ) (τ:ℕ→NNReal) (n:ℕ) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  markedPieceMartingale (embeddedSupport S) (fun i=>labFieldMartingale S D p (q i)) τ n t a
def labFieldPieceEnergy (S D:Finset ℤ) (p:ℤ→ℝ) (q:ℕ→ℤ→ℤ→ℝ) (τ:ℕ→NNReal) (n:ℕ):ℝ:=
  ∑i∈Finset.range n,((τ (i+1):ℝ)-(τ i:ℝ))*labFieldSquareRateBound S D p (q i)
theorem labFieldPieceMartingale_terminalBound (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (q:ℕ→ℤ→ℤ→ℝ) (hq:∀i u,u∉D→∀z,q i u z=0) (C:ℕ→ℝ) (hC:∀i,0≤C i) (hBq:∀i u z,|q i u z|≤C i)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ):
    (∫a,(labFieldPieceMartingale S D p q τ n (τ n) a)^2∂pathLaw S ρ hρ hρ1 p hp)≤labFieldPieceEnergy S D p q τ n:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let M:=fun i=>labFieldMartingale S D p (q i)
  have hM(i:ℕ):asepFiniteRangeMarkedNaturalMartingaleProperty (embeddedSupport S) μ (M i):=labFieldMartingale_natural S D hS ρ hρ hρ1 p hp hpos (q i) (hq i) (C i) (hC i) (hBq i)
  have hL:=fun i=>labFieldMartingale_memLp2 S D hS ρ hρ hρ1 p hp hpos (q i) (hq i) (C i) (hC i) (hBq i)
  unfold labFieldPieceMartingale labFieldPieceEnergy
  rw [markedPieceMartingale_terminalEnergy (embeddedSupport S) μ M hM hL τ hτ n]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_comm]
  exact labFieldMartingale_terminalBound S D hS ρ hρ hρ1 p hp hpos (q i) (hq i) (C i) (hC i) (hBq i) _ _ (hτ (Nat.le_succ i))
theorem labFieldPieceMartingale_maximal (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (q:ℕ→ℤ→ℤ→ℝ) (hq:∀i u,u∉D→∀z,q i u z=0) (C:ℕ→ℝ) (hC:∀i,0≤C i) (hBq:∀i u z,|q i u z|≤C i)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (ε:ℝ) (hε:0<ε):
    (pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤τ n∧ε < |labFieldPieceMartingale S D p q τ n t a|}≤
      ENNReal.ofReal (labFieldPieceEnergy S D p q τ n/ε^2):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let M:=fun i=>labFieldMartingale S D p (q i)
  have hM(i:ℕ):asepFiniteRangeMarkedNaturalMartingaleProperty (embeddedSupport S) μ (M i):=labFieldMartingale_natural S D hS ρ hρ hρ1 p hp hpos (q i) (hq i) (C i) (hC i) (hBq i)
  have hL:=fun i=>labFieldMartingale_memLp2 S D hS ρ hρ hρ1 p hp hpos (q i) (hq i) (C i) (hC i) (hBq i)
  have hR:∀ᵐa∂μ,∀(i:ℕ)(t:ℝ),0≤t→Tendsto (fun v:ℝ=>M i v.toNNReal a) (𝓝[≥] t) (𝓝 (M i t.toNNReal a)):=by
    rw [ae_all_iff]
    intro i
    exact labFieldMartingale_rightAE S D hS ρ hρ hρ1 p hp (q i) (hq i) (C i) (hC i) (hBq i)
  have H:=markedPieceMartingale_maximal (embeddedSupport S) μ M hM hL hR τ hτ n ε hε
  apply H.trans
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold labFieldPieceEnergy
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_comm]
  exact labFieldMartingale_terminalBound S D hS ρ hρ hρ1 p hp hpos (q i) (hq i) (C i) (hC i) (hBq i) _ _ (hτ (Nat.le_succ i))
theorem labFieldPieceMartingale_exactAE (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (q:ℕ→ℤ→ℤ→ℝ) (hq:∀i u,u∉D→∀z,q i u z=0) (C:ℕ→ℝ) (hC:∀i,0≤C i) (hBq:∀i u z,|q i u z|≤C i)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,
      labFieldPieceMartingale S D p q τ n t a=
        ∑i∈Finset.range n,(labFieldJumpTotal S D (q i) a (τ i) (labTimeClip (τ i) (τ (i+1)) t)-
          ∫v in (τ i:ℝ)..(labTimeClip (τ i) (τ (i+1)) t:ℝ),labFieldRate S D p (q i) (actualLabOccupation S a v.toNNReal)):=by
  have H:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀i:ℕ,∀s t:NNReal,s≤t→
    labFieldMartingale S D p (q i) t a-labFieldMartingale S D p (q i) s a=
      labFieldJumpTotal S D (q i) a s t-∫v in (s:ℝ)..(t:ℝ),labFieldRate S D p (q i) (actualLabOccupation S a v.toNNReal):=by
    rw [ae_all_iff];intro i
    exact labFieldMartingale_incrementAE S D hS ρ hρ hρ1 p hp (q i) (hq i) (C i) (hC i) (hBq i)
  filter_upwards [H] with a h
  intro t
  unfold labFieldPieceMartingale markedPieceMartingale
  apply Finset.sum_congr rfl
  intro i hi
  exact h i _ _ (labTimeClip_bounds _ _ (hτ (Nat.le_succ i)) _).1
#print axioms labFieldPieceMartingale_terminalBound
#print axioms labFieldPieceMartingale_maximal
#print axioms labFieldPieceMartingale_exactAE
end
end ASEP1D
