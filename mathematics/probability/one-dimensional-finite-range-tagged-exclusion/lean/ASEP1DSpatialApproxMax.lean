import ASEP1DGapCenteredCylinderApprox
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem spatialMax_difference_le {α:Type*} (X Y:ℕ→α→ℝ) (N:ℕ) (a:α):
    spatialMax X N a≤spatialMax Y N a+∑i∈Finset.range N,|X i a-Y i a|:=by
  unfold spatialMax
  apply Finset.sup'_le
  intro n hn
  have hnN:n≤N:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have H:|spatialPartial X n a-spatialPartial Y n a|≤∑i∈Finset.range N,|X i a-Y i a|:=by
    unfold spatialPartial
    rw [←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hnN) (fun _ _ _=>abs_nonneg _))
  have H2:|spatialPartial Y n a|≤(Finset.range (N+1)).sup' (by simp) (fun j=>|spatialPartial Y j a|):=Finset.le_sup' (f:=fun j=>|spatialPartial Y j a|) hn
  have H3:=abs_sub_le (spatialPartial X n a) (spatialPartial Y n a) 0
  rw [sub_zero,sub_zero] at H3
  linarith
theorem spatialMax_integrable {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ] (X:ℕ→α→ℝ)
    (hX:∀i,Integrable (X i) μ) (N:ℕ):
    Integrable (spatialMax X N) μ:=by
  induction N with
  | zero =>
    have E:spatialMax X 0=fun _=>0:=by
      funext a
      unfold spatialMax
      apply le_antisymm
      · apply Finset.sup'_le
        intro i hi
        have :i=0:=by have :=Finset.mem_range.mp hi;omega
        simp [this,spatialPartial]
      · exact spatialMax_nonneg X 0 a
    rw [E]
    exact integrable_const _
  | succ n ih =>
    have hp:Integrable (fun a=>|spatialPartial X (n+1) a|) μ:=(integrable_finset_sum _ (fun j hj=>hX j)).abs
    have E:spatialMax X (n+1)=fun a=>max (|spatialPartial X (n+1) a|) (spatialMax X n a):=by
      funext a
      unfold spatialMax
      apply le_antisymm
      · apply Finset.sup'_le
        intro i hi
        have h:=Finset.mem_range.mp hi
        by_cases he:i=n+1
        · rw [he];exact le_max_left _ _
        · exact (Finset.le_sup' (f:=fun j=>|spatialPartial X j a|) (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
      · apply max_le
        · exact Finset.le_sup' (f:=fun j=>|spatialPartial X j a|) (Finset.mem_range.mpr (by omega))
        · apply Finset.sup'_le
          intro i hi
          exact Finset.le_sup' (f:=fun j=>|spatialPartial X j a|) (Finset.mem_range.mpr (by have :=Finset.mem_range.mp hi;omega))
    rw [E]
    exact hp.sup ih
theorem spatialMax_expected_difference {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    (X Y:ℕ→α→ℝ) (hX:∀i,Integrable (X i) μ) (hY:∀i,Integrable (Y i) μ)
    (e:ℝ) (he:∀i,(∫a,|X i a-Y i a|∂μ)≤e) (N:ℕ):
    (∫a,spatialMax X N a∂μ)≤(∫a,spatialMax Y N a∂μ)+(N:ℝ)*e:=by
  have hD:Integrable (fun a=>∑i∈Finset.range N,|X i a-Y i a|) μ:=integrable_finset_sum _ (fun i hi=>((hX i).sub (hY i)).abs)
  have H:=integral_mono (spatialMax_integrable μ X hX N) ((spatialMax_integrable μ Y hY N).add hD) (spatialMax_difference_le X Y N)
  simp only [Pi.add_apply] at H
  rw [integral_add (spatialMax_integrable μ Y hY N) hD] at H
  have hEach(i:ℕ):Integrable (fun a=>|X i a-Y i a|) μ:=((hX i).sub (hY i)).abs
  rw [integral_finset_sum _ (fun i hi=>hEach i)] at H
  refine H.trans (add_le_add_left ?_ _)
  calc
    _≤∑i∈Finset.range N,e:=Finset.sum_le_sum (fun i hi=>he i)
    _=_:=by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
#print axioms spatialMax_difference_le
#print axioms spatialMax_integrable
#print axioms spatialMax_expected_difference
end
end ASEP1D
