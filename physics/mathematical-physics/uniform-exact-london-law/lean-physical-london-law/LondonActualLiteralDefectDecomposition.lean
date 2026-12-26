import LondonActualLiteralCoulombIntegrability
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {I T:Type*}[Fintype I][DecidableEq I][Fintype T][DecidableEq T]

lemma london_defect_cell_same (home:T→Option I)(j k:T):
    londonDefectCell home (Sum.inr j)=londonDefectCell home (Sum.inr k) ↔
      (∃i:I,home j=some i ∧ home k=some i)∨(j=k ∧ home j=none):=by
  cases hj:home j <;> cases hk:home k <;> simp [londonDefectCell,hj,hk,eq_comm]
  intro h;subst k;simp_all

lemma london_defect_reserve_full (z:T→E)(home:T→Option I)(i:I):
    londonIonicReservedRepulsion z home i=(1/4:ℝ)*∑j:T,∑k:T,
      if home j=some i ∧ home k=some i then londonCoulombKernel (z j) (z k) else 0:=by
  unfold londonIonicReservedRepulsion
  congr 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl;intro j _
  by_cases hj:home j=some i
  · simp only [hj,if_pos,true_and]
    have hm:j∈Finset.univ.filter (fun k:T=>home k=some i):=by simp [hj]
    calc
      _=(∑b∈(Finset.univ.filter (fun k:T=>home k=some i)).erase j,londonCoulombKernel (z j) (z b))+londonCoulombKernel (z j) (z j):=by simp [londonCoulombKernel]
      _=∑b∈Finset.univ.filter (fun k:T=>home k=some i),londonCoulombKernel (z j) (z b):=Finset.sum_erase_add _ _ hm
      _=_:=Finset.sum_filter _ _
  · simp [hj]

/-- Exact Coulomb decomposition on the true non-neutral charge labels.
The two intraionic half-repulsion payments add to the original full
pair repulsion. Exterior electrons are singleton groups, not omitted. -/
theorem actual_london_literal_defect_decomposition (Y:I→E)(z:T→E)(home:T→Option I):
    londonLiteralCoulombPotential Y z=
      -(∑i:I,∑j:T,if home j=some i then londonCoulombKernel (Y i) (z j) else 0)+
      2*(∑i:I,londonIonicReservedRepulsion z home i)+
      londonDefectCross home (fun a b=>londonCoulombKernel (londonDefectLocation Y z a) (londonDefectLocation Y z b)):=by
  let K:=(fun a b:I⊕T=>londonCoulombKernel (londonDefectLocation Y z a) (londonDefectLocation Y z b))
  have hs:∀a b,K a b=K b a:=fun a b=>london_literal_coulomb_swap _ _
  rw [actual_london_defect_cross_split home K hs]
  have hNN:(∑i:I,∑k:I,if i≠k then K (Sum.inl i) (Sum.inl k) else 0)=∑i:I,∑k:I,londonCoulombKernel (Y i) (Y k):=by
    apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro k _
    by_cases h:i=k
    · subst k;simp [londonCoulombKernel]
    · simp [h,K,londonDefectLocation]
  have hNE:(∑i:I,∑j:T,londonCoulombKernel (Y i) (z j))=
    (∑i:I,∑j:T,if home j=some i then londonCoulombKernel (Y i) (z j) else 0)+
    (∑i:I,∑j:T,if home j≠some i then K (Sum.inl i) (Sum.inr j) else 0):=by
    simp only [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
    by_cases h:home j=some i <;> simp [h,K,londonDefectLocation]
  have hIn(j k:T):
      (if londonDefectCell home (Sum.inr j)=londonDefectCell home (Sum.inr k) then londonCoulombKernel (z j) (z k) else 0)=
      ∑i:I,if home j=some i ∧ home k=some i then londonCoulombKernel (z j) (z k) else 0:=by
    cases hj:home j with
    | none=>
      by_cases h:j=k
      · subst k;simp [londonCoulombKernel,hj]
      · simp [london_defect_cell_same, hj,h]
    | some i=>
      have H:(∑a:I,if home j=some a ∧ home k=some a then londonCoulombKernel (z j) (z k) else 0)=
        if home k=some i then londonCoulombKernel (z j) (z k) else 0:=by
        rw [Finset.sum_eq_single i]
        · simp [hj]
        · intro b _ hb;simp [hj,Ne.symm hb]
        · simp
      rw [hj] at H
      rw [H]
      cases hk:home k <;> simp [londonDefectCell,hj,hk,eq_comm]
  have hEE:(∑j:T,∑k:T,londonCoulombKernel (z j) (z k))=
    (∑j:T,∑k:T,if londonDefectCell home (Sum.inr j)≠londonDefectCell home (Sum.inr k) then K (Sum.inr j) (Sum.inr k) else 0)+
      4*(∑i:I,londonIonicReservedRepulsion z home i):=by
    have hPart:(∑j:T,∑k:T,londonCoulombKernel (z j) (z k))=
      (∑j:T,∑k:T,if londonDefectCell home (Sum.inr j)≠londonDefectCell home (Sum.inr k) then K (Sum.inr j) (Sum.inr k) else 0)+
      (∑j:T,∑k:T,if londonDefectCell home (Sum.inr j)=londonDefectCell home (Sum.inr k) then londonCoulombKernel (z j) (z k) else 0):=by
      simp only [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro j _;apply Finset.sum_congr rfl;intro k _
      by_cases h:londonDefectCell home (Sum.inr j)=londonDefectCell home (Sum.inr k)<;>simp [h,K,londonDefectLocation]
    rw [hPart]
    congr 1
    simp_rw [hIn,london_defect_reserve_full]
    rw [←Finset.mul_sum]
    calc
      _=∑j:T,∑i:I,∑k:T,if home j=some i ∧ home k=some i then londonCoulombKernel (z j) (z k) else 0:=by
        apply Finset.sum_congr rfl;intro j _;rw [Finset.sum_comm]
      _=∑i:I,∑j:T,∑k:T,if home j=some i ∧ home k=some i then londonCoulombKernel (z j) (z k) else 0:=by rw [Finset.sum_comm]
      _=_:=by ring
  unfold londonLiteralCoulombPotential
  rw [←hNN,hNE,hEE]
  ring

#print axioms actual_london_literal_defect_decomposition
end
end LondonLower
