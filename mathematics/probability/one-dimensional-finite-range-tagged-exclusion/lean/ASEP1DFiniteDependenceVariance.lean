import ASEP1DGapCylinderIndependence
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem finiteDependenceRange_variance {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    (X:ℕ→α→ℝ) (hX:∀i,Measurable (X i)) (B:ℝ) (hB:0≤B) (hBd:∀i a,|X i a|≤B)
    (w:ℕ) (hCross:∀i j,¬(j ≤ i + w ∧ i ≤ j + w)→(∫a,X i a*X j a∂μ)=0) (n:ℕ):
    (∫a,(∑i∈Finset.range n,X i a)^2∂μ)≤((2*w+1:ℕ):ℝ)*(n:ℝ)*B^2:=by
  have hI(i j:ℕ):Integrable (fun a=>X i a*X j a) μ:=Integrable.of_bound ((hX i).mul (hX j)).stronglyMeasurable.aestronglyMeasurable (B^2) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_mul,pow_two];exact mul_le_mul (hBd _ _) (hBd _ _) (abs_nonneg _) hB)
  let C:=fun i j=>∫a,X i a*X j a∂μ
  have hC(i j:ℕ):C i j≤B^2:=by
    have H:=norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun a=>X i a*X j a) (C:=B^2) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_mul,pow_two];exact mul_le_mul (hBd _ _) (hBd _ _) (abs_nonneg _) hB)
    exact (le_abs_self _).trans (by simpa [Measure.real,measure_univ,Real.norm_eq_abs,C] using H)
  have hS(i:ℕ):(∑j∈Finset.range n,C i j)≤((2*w+1:ℕ):ℝ)*B^2:=by
    let A:=(Finset.range n).filter (fun j=>j ≤ i + w ∧ i ≤ j + w)
    have E:(∑j∈Finset.range n,C i j)=∑j∈A,C i j:=by
      unfold A
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j hj
      split_ifs with h
      · rfl
      · exact hCross _ _ h
    have hA:A⊆Finset.Icc (i-w) (i+w):=by
      intro j hj
      have H: j ≤ i + w ∧ i ≤ j + w:=(Finset.mem_filter.mp hj).2
      exact Finset.mem_Icc.mpr ⟨by omega,H.1⟩
    have hCard:A.card≤2*w+1:=by
      have H:=Finset.card_le_card hA
      rw [Nat.card_Icc] at H
      omega
    rw [E]
    calc
      _≤∑j∈A,B^2:=Finset.sum_le_sum (fun j hj=>hC _ _)
      _≤_:=by rw [Finset.sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (sq_nonneg _)
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finset_sum _ (fun i hi=>integrable_finset_sum _ (fun j hj=>hI i j))]
  simp_rw [integral_finset_sum _ (fun j hj=>hI _ j)]
  change (∑i∈Finset.range n,∑j∈Finset.range n,C i j)≤_
  calc
    _≤∑i∈Finset.range n,((2*w+1:ℕ):ℝ)*B^2:=Finset.sum_le_sum (fun i hi=>hS i)
    _=_:=by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul];ring
#print axioms finiteDependenceRange_variance
end
end ASEP1D
