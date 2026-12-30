import ASEP1DRankStepMeanBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem nonnegativeMeshSecondMoment {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (n:ℕ) (Z:ℕ→Ω→ℝ) (hZ:∀i,Measurable (Z i)) (M C:ℝ) (hM:0≤M) (hC:0≤C)
    (hB:∀i a,0≤Z i a∧Z i a≤M)
    (hm:∀i∈Finset.range n,(∫a,Z i a ∂μ)≤C)
    (hcross:∀i j:ℕ,i<j→j<n→(∫a,Z i a*Z j a ∂μ)≤C^2):
    (∫a,(∑i∈Finset.range n,Z i a)^2 ∂μ)≤(n:ℝ)*M*C+(n:ℝ)^2*C^2:=by
  have hi:∀i,Integrable (Z i) μ:=fun i=>Integrable.of_bound (hZ i).stronglyMeasurable.aestronglyMeasurable M
    (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg (hB i a).1];exact (hB i a).2)
  have hij:∀i j,Integrable (fun a=>Z i a*Z j a) μ:=fun i j=>Integrable.of_bound
    ((hZ i).mul (hZ j)).stronglyMeasurable.aestronglyMeasurable (M*M)
    (Eventually.of_forall fun a=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hB i a).1 (hB j a).1)]
      exact mul_le_mul (hB i a).2 (hB j a).2 (hB j a).1 hM)
  have hsum:∀i,Integrable (fun a=>∑j∈Finset.range n,Z i a*Z j a) μ:=fun i=>integrable_finset_sum _ fun j _=>hij i j
  have hdiag:∀i∈Finset.range n,(∫a,Z i a*Z i a ∂μ)≤M*C:=by
    intro i hi'
    calc
      _≤∫a,M*Z i a ∂μ:=integral_mono (hij i i) ((hi i).const_mul M) (fun a=>mul_le_mul_of_nonneg_right (hB i a).2 (hB i a).1)
      _≤M*C:=by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left (hm i hi') hM
  have hpair:∀i∈Finset.range n,∀j∈Finset.range n,(∫a,Z i a*Z j a ∂μ)≤(if i=j then M*C else 0)+C^2:=by
    intro i hi' j hj'
    by_cases he:i=j
    · subst j;rw [if_pos rfl];exact (hdiag i hi').trans (le_add_of_nonneg_right (sq_nonneg _))
    · rw [if_neg he,zero_add]
      rcases lt_or_gt_of_ne he with h|h
      · exact hcross i j h (Finset.mem_range.mp hj')
      · simp_rw [mul_comm (Z i _) (Z j _)]
        exact hcross j i h (Finset.mem_range.mp hi')
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _=>hsum i)]
  simp_rw [integral_finset_sum _ (fun j _=>hij _ j)]
  calc
    _≤∑i∈Finset.range n,∑j∈Finset.range n,((if i=j then M*C else 0)+C^2):=
      Finset.sum_le_sum fun i hi=>Finset.sum_le_sum fun j hj=>hpair i hi j hj
    _=_:=by
      simp_rw [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      have he:∑i∈Finset.range n,(if i∈Finset.range n then M*C else 0)=(n:ℝ)*(M*C):=by
        rw [Finset.sum_congr rfl (fun i hi=>if_pos hi),Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      rw [he]
      ring
#print axioms nonnegativeMeshSecondMoment
end
end ASEP1D
