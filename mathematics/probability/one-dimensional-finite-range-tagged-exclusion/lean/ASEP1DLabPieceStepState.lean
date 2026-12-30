import ASEP1DLabPiecewisePhysicalMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
def labPieceStepState (τ:ℕ→NNReal) (n:ℕ) (F:ℕ→(ℤ→Bool)→ℝ) (v:ℝ) (η:ℤ→Bool):ℝ:=
  ∑i∈Finset.range n,if v∈Ioc (τ i:ℝ) (τ (i+1):ℝ) then F i η else 0
theorem labPieceStepState_measurable (τ:ℕ→NNReal) (n:ℕ) (F:ℕ→(ℤ→Bool)→ℝ) (hF:∀i,Measurable (F i)):
    Measurable (Function.uncurry (labPieceStepState τ n F)):=by
  unfold labPieceStepState Function.uncurry
  apply Finset.measurable_sum
  intro i hi
  exact Measurable.ite (measurable_fst measurableSet_Ioc) ((hF i).comp measurable_snd) measurable_const
theorem labPieceTime_disjoint (τ:ℕ→NNReal) (hτ:Monotone τ) (v:ℝ) (i j:ℕ)
    (hi:v∈Ioc (τ i:ℝ) (τ (i+1):ℝ)) (hj:v∈Ioc (τ j:ℝ) (τ (j+1):ℝ)):i=j:=by
  by_contra he
  rcases lt_or_gt_of_ne he with h|h
  · have H:(τ (i+1):ℝ)≤(τ j:ℝ):=NNReal.coe_le_coe.mpr (hτ (Nat.succ_le_of_lt h))
    linarith [hi.2,hj.1]
  · have H:(τ (j+1):ℝ)≤(τ i:ℝ):=NNReal.coe_le_coe.mpr (hτ (Nat.succ_le_of_lt h))
    linarith [hj.2,hi.1]
theorem labPieceStepState_choice (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (F:ℕ→(ℤ→Bool)→ℝ) (v:ℝ):
    (∀η,labPieceStepState τ n F v η=0)∨∃i∈Finset.range n,∀η,labPieceStepState τ n F v η=F i η:=by
  by_cases h:∃i∈Finset.range n,v∈Ioc (τ i:ℝ) (τ (i+1):ℝ)
  · obtain ⟨i,hi,hv⟩:=h
    right
    refine ⟨i,hi,fun η=>?_⟩
    unfold labPieceStepState
    rw [Finset.sum_eq_single i,if_pos hv]
    · intro j hj hji
      rw [if_neg fun hjv=>hji (labPieceTime_disjoint τ hτ v j i hjv hv)]
    · exact fun hn=>False.elim (hn hi)
  · left;intro η
    unfold labPieceStepState
    exact Finset.sum_eq_zero fun i hi=>if_neg (fun hv=>h ⟨i,hi,hv⟩)
theorem labPieceStepState_bound (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (F:ℕ→(ℤ→Bool)→ℝ) (C:ℝ) (hC:0≤C) (hB:∀i∈Finset.range n,∀η,|F i η|≤C):
    ∀v η,|labPieceStepState τ n F v η|≤C:=by
  intro v η
  rcases labPieceStepState_choice τ hτ n F v with h|⟨i,hi,h⟩
  · rw [h,abs_zero];exact hC
  · rw [h];exact hB i hi η
theorem labPieceStepState_staticSqBound (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (F:ℕ→(ℤ→Bool)→ℝ)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (A:ℝ) (hA:0≤A)
    (hB:∀i∈Finset.range n,(∫η,F i η^2∂palmMeasure ρ hρ hρ1)≤A):
    ∀v,(∫η,labPieceStepState τ n F v η^2∂palmMeasure ρ hρ hρ1)≤A:=by
  intro v
  rcases labPieceStepState_choice τ hτ n F v with h|⟨i,hi,h⟩
  · simp_rw [h,zero_pow (by norm_num:2≠0),integral_zero];exact hA
  · simp_rw [h];exact hB i hi
#print axioms labPieceStepState_measurable
#print axioms labPieceTime_disjoint
#print axioms labPieceStepState_choice
#print axioms labPieceStepState_bound
#print axioms labPieceStepState_staticSqBound
end
end ASEP1D
