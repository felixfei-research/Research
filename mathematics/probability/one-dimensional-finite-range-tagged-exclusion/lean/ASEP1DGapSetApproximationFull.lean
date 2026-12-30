import ASEP1DGapSetApproximation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem finiteCoordApprox_countableUnion (μ:Measure (ℤ→ℕ)) [IsFiniteMeasure μ] (A:ℕ→Set (ℤ→ℕ))
    (hM:∀i,MeasurableSet (A i)) (hA:∀i,finiteCoordApprox μ (A i)):
    finiteCoordApprox μ (⋃i,A i):=by
  intro ε hε
  let U:=⋃i,A i
  let V:=fun n=>⋃i∈Finset.range n,A i
  let W:=fun n=>U\V n
  have hV(n:ℕ):MeasurableSet (V n):=MeasurableSet.iUnion fun i=>MeasurableSet.iUnion fun _=>hM i
  have hm:Monotone V:=by
    intro i j hij x hx
    simp only [V,Set.mem_iUnion,Finset.mem_range] at hx ⊢
    obtain ⟨k,hk,hx⟩:=hx
    exact ⟨k,hk.trans_le hij,hx⟩
  have hW:Antitone W:=fun i j hij=>sdiff_le_sdiff_left (hm hij)
  have hWM:∀n,NullMeasurableSet (W n) μ:=fun n=>((MeasurableSet.iUnion hM).diff (hV n)).nullMeasurableSet
  have hE:(⋂n,W n)=∅:=by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have H:=Set.mem_iInter.mp hx
    obtain ⟨k,hk⟩:=Set.mem_iUnion.mp (H 0).1
    exact (H (k+1)).2 (Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),hk⟩⟩)
  have hT:=tendsto_measure_iInter_atTop hWM hW ⟨0,measure_ne_top _ _⟩
  rw [hE,measure_empty] at hT
  have H:=ENNReal.tendsto_atTop_zero.mp hT (ENNReal.ofReal (ε/4)) (by positivity)
  obtain ⟨N,hN⟩:=H
  have hUV:V N⊆U:=by intro x hx;obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hx;exact Set.mem_iUnion.mpr ⟨i,(Set.mem_iUnion.mp hi).choose_spec⟩
  have he:symmDiff U (V N)=W N:=by
    ext x
    simp only [symmDiff_def,Set.sup_eq_union,Set.mem_union,Set.mem_diff,W]
    have E:=@hUV x
    tauto
  have hTail:μ.real (symmDiff U (V N))≤ε/4:=by
    rw [he]
    unfold Measure.real
    have E:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN N le_rfl)
    simpa [ENNReal.toReal_ofReal (by positivity:0≤ε/4)] using E
  obtain ⟨B,hB,hF,hVB⟩:=finiteCoordApprox_finiteUnion μ A hA N (ε/2) (by positivity)
  refine ⟨B,hB,hF,?_⟩
  have Hb:μ.real (symmDiff U B)≤μ.real (symmDiff U (V N))+μ.real (symmDiff (V N) B):=by
    unfold Measure.real
    rw [←ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (by simp [measure_ne_top]) (measure_symmDiff_le _ _ _)
  change μ.real (symmDiff U B)<ε
  change μ.real (symmDiff (V N) B)<ε/2 at hVB
  linarith
theorem finiteCoordApprox_all (μ:Measure (ℤ→ℕ)) [IsFiniteMeasure μ] (A:Set (ℤ→ℕ)) (hA:MeasurableSet A):
    finiteCoordApprox μ A:=by
  induction A,hA using MeasurableSpace.induction_on_inter (generateFrom_measurableCylinders (α:=fun _:ℤ=>ℕ)).symm isPiSystem_measurableCylinders with
  | empty =>exact finiteCoordApprox_of_event μ ∅ MeasurableSet.empty finiteCoordEvent_empty
  | basic t ht=>exact finiteCoordApprox_of_event μ t (by rw [←generateFrom_measurableCylinders (α:=fun _:ℤ=>ℕ)];exact MeasurableSpace.measurableSet_generateFrom ht) (finiteCoordEvent_of_measurableCylinder _ ht)
  | compl t ht ih=>exact finiteCoordApprox_compl μ t ih
  | iUnion f hd hfm ih=>exact finiteCoordApprox_countableUnion μ f hfm ih
#print axioms finiteCoordApprox_countableUnion
#print axioms finiteCoordApprox_all
end
end ASEP1D
