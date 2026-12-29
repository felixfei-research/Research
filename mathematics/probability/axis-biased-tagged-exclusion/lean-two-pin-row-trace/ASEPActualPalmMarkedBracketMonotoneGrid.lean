import ASEPActualPalmMarkedTaggedKVCorrectedLimitBracketFull
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMonotoneGridUniform (f:NNReal→ℝ) (hf:Monotone f) (c:ℝ) (hc:0≤c)
    (T:NNReal) (N n:ℕ) (hN:T≤N) (hn:0<n) (ε:ℝ) (he:0≤ε)
    (hGrid:∀i≤N*n,|f (actualPalmMarkedClippedMeshTime T n i)-c*(actualPalmMarkedClippedMeshTime T n i:ℝ)|≤ε):
    ∀t≤T,|f t-c*(t:ℝ)|≤ε+c/(n:ℝ):=by
  intro t ht
  let q:=actualPalmMarkedClippedMeshTime T n
  have hM:Monotone q:=actualPalmMarkedClippedMeshTimeMono T n
  have h0:q 0=0:=actualPalmMarkedClippedMeshTimeZero T n
  have hEnd:q (N*n)=T:=actualPalmMarkedClippedMeshTimeEnd T N n hN hn
  have hex:∃i,t≤q i:=⟨N*n,by rw [hEnd];exact ht⟩
  let i:=Nat.find hex
  have hi:t≤q i:=Nat.find_spec hex
  have hiN:i≤N*n:=Nat.find_min' hex (show t≤q (N*n) by rw [hEnd];exact ht)
  have hG:=hGrid i hiN
  rcases Nat.eq_zero_or_pos i with hiz|hip
  · rw [hiz,h0] at hi
    have htz:t=0:=le_antisymm hi (zero_le _)
    rw [htz,←h0]
    exact (hGrid 0 (zero_le _)).trans (le_add_of_nonneg_right (div_nonneg hc (by positivity)))
  · let j:=i-1
    have hj:j < i:=by dsimp [j];omega
    have hji:j+1=i:=by dsimp [j];omega
    have hjt:q j<t:=lt_of_not_ge (Nat.find_min hex hj)
    have hG2:=hGrid j (hj.le.trans hiN)
    have hStep:=actualPalmMarkedClippedMeshStepBound T n j hn
    rw [show j+1=i from hji] at hStep
    have hs:(q i:ℝ)-(q j:ℝ)≤1/(n:ℝ):=hStep.2
    have hti:(t:ℝ)≤(q i:ℝ):=by exact_mod_cast hi
    have hjt':(q j:ℝ)≤(t:ℝ):=by exact_mod_cast hjt.le
    have hDif1:c*((q i:ℝ)-(t:ℝ))≤c/(n:ℝ):=by
      rw [show c/(n:ℝ)=c*(1/(n:ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) hc
    have hDif2:c*((t:ℝ)-(q j:ℝ))≤c/(n:ℝ):=by
      rw [show c/(n:ℝ)=c*(1/(n:ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) hc
    rw [abs_le] at hG hG2 ⊢
    have hF1:=hf hi
    have hF2:=hf hjt.le
    change -ε≤f (q i)-c*(q i:ℝ)∧f (q i)-c*(q i:ℝ)≤ε at hG
    change -ε≤f (q j)-c*(q j:ℝ)∧f (q j)-c*(q j:ℝ)≤ε at hG2
    constructor <;> nlinarith [hG.2,hG2.1]

#print axioms actualPalmMonotoneGridUniform
end
end ASEPTwoPin
