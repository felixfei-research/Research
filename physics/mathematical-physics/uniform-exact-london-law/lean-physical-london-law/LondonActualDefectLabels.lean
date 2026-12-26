import LondonActualExteriorSmearLoss

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {E:Type*} {I:Type*} [Fintype I] [DecidableEq I] {J:Type*} [Fintype J] [DecidableEq J]

/-- Genuine labels: one ionic nucleus per cell, all assigned or
exterior defect electrons. An exterior electron is its own group. -/
def londonDefectLocation (y:I→E)(z:J→E):I⊕J→E:=Sum.elim y z

def londonDefectWeight : I⊕J→ℝ:=Sum.elim (fun _=>1) (fun _=> -1)

def londonDefectCell (home:J→Option I):I⊕J→I⊕J:=
  Sum.elim Sum.inl (fun j=>match home j with | some i=>Sum.inl i | none=>Sum.inr j)

def londonDefectRadius (home:J→Option I)(R:I→ℝ)(U:ℝ):I⊕J→ℝ:=
  Sum.elim R (fun j=>(home j).elim U R)

def londonDefectCross (home:J→Option I)(K:(I⊕J)→(I⊕J)→ℝ):ℝ:=
  (1/2:ℝ)*∑a:I⊕J,∑b:I⊕J,if londonDefectCell home a≠londonDefectCell home b then
    londonDefectWeight a*londonDefectWeight b*K a b else 0

theorem actual_london_defect_cell_cross (home:J→Option I)(i:I)(j:J):
    londonDefectCell home (Sum.inl i)≠londonDefectCell home (Sum.inr j) ↔ home j≠some i:=by
  cases h:home j <;> simp [londonDefectCell,h,ne_comm]

/-- Exact ordered signed cross sum with the physical factors:
like-charge pairs have factor one-half, unlike-charge terms
occur once (not twice). All within-cell interactions removed. -/
theorem actual_london_defect_cross_split
    (home:J→Option I)(K:(I⊕J)→(I⊕J)→ℝ)(hSym:∀a b,K a b=K b a):
    londonDefectCross home K=
    (1/2:ℝ)*(∑i:I,∑k:I,if i≠k then K (Sum.inl i) (Sum.inl k) else 0)+
    (1/2:ℝ)*(∑j:J,∑k:J,if londonDefectCell home (Sum.inr j)≠londonDefectCell home (Sum.inr k)
      then K (Sum.inr j) (Sum.inr k) else 0)-
    (∑i:I,∑j:J,if home j≠some i then K (Sum.inl i) (Sum.inr j) else 0):=by
  let N:=fun i k:I=>if i≠k then K (Sum.inl i) (Sum.inl k) else 0
  let A:=fun j k:J=>if londonDefectCell home (Sum.inr j)≠londonDefectCell home (Sum.inr k)
      then K (Sum.inr j) (Sum.inr k) else 0
  let X:=fun i:I=>fun j:J=>if home j≠some i then K (Sum.inl i) (Sum.inr j) else 0
  unfold londonDefectCross
  simp only [Fintype.sum_sum_type,Finset.sum_add_distrib]
  have hNN:(∑i:I,∑k:I,if londonDefectCell home (Sum.inl i)≠londonDefectCell home (Sum.inl k) then
      londonDefectWeight (I:=I) (J:=J) (Sum.inl i)*londonDefectWeight (I:=I) (J:=J) (Sum.inl k)*K (Sum.inl i) (Sum.inl k) else 0)=
      ∑i:I,∑k:I,N i k:=by simp [N,londonDefectCell,londonDefectWeight]
  have hAA:(∑j:J,∑k:J,if londonDefectCell home (Sum.inr j)≠londonDefectCell home (Sum.inr k) then
      londonDefectWeight (I:=I) (J:=J) (Sum.inr j)*londonDefectWeight (I:=I) (J:=J) (Sum.inr k)*K (Sum.inr j) (Sum.inr k) else 0)=
      ∑j:J,∑k:J,A j k:=by simp [A,londonDefectWeight]
  have hXA:(∑i:I,∑j:J,if londonDefectCell home (Sum.inl i)≠londonDefectCell home (Sum.inr j) then
      londonDefectWeight (I:=I) (J:=J) (Sum.inl i)*londonDefectWeight (I:=I) (J:=J) (Sum.inr j)*K (Sum.inl i) (Sum.inr j) else 0)=
      -(∑i:I,∑j:J,X i j):=by
    simp only [←Finset.sum_neg_distrib,actual_london_defect_cell_cross,londonDefectWeight,Sum.elim_inl,Sum.elim_inr]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold X
    split <;> simp [*]
  have hAX:(∑j:J,∑i:I,if londonDefectCell home (Sum.inr j)≠londonDefectCell home (Sum.inl i) then
      londonDefectWeight (I:=I) (J:=J) (Sum.inr j)*londonDefectWeight (I:=I) (J:=J) (Sum.inl i)*K (Sum.inr j) (Sum.inl i) else 0)=
      -(∑i:I,∑j:J,X i j):=by
    rw [Finset.sum_comm,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have H:londonDefectCell home (Sum.inr j)≠londonDefectCell home (Sum.inl i) ↔ home j≠some i:=
      ne_comm.trans (actual_london_defect_cell_cross home i j)
    by_cases hh:home j≠some i
    · simp [X,hh,H.mpr hh,londonDefectWeight,hSym (Sum.inr j) (Sum.inl i)]
    · have he:home j=some i:=not_ne_iff.mp hh
      have hc:londonDefectCell home (Sum.inr j)=londonDefectCell home (Sum.inl i):=not_ne_iff.mp (fun h=>hh (H.mp h))
      simp [X,he,hc]
  rw [hNN,hAA,hXA,hAX]
  change 1/2*((∑i,∑k,N i k)+-(∑i,∑j,X i j)+
    (-(∑i,∑j,X i j)+(∑j,∑k,A j k)))=_
  unfold N A X
  ring

/-- A cross-sum comparison from the actual opposite-charge
softening budget and like-charge Newton inequalities. -/
theorem actual_london_defect_cross_comparison
    (home:J→Option I)(K P:(I⊕J)→(I⊕J)→ℝ)(hK:∀a b,K a b=K b a)(hP:∀a b,P a b=P b a)
    (hNN:∀i k:I,i≠k→P (Sum.inl i) (Sum.inl k)≤K (Sum.inl i) (Sum.inl k))
    (hEE:∀j k:J,londonDefectCell home (Sum.inr j)≠londonDefectCell home (Sum.inr k)→
      P (Sum.inr j) (Sum.inr k)≤K (Sum.inr j) (Sum.inr k))
    (C:ℝ)(hLoss:(∑i:I,∑j:J,if home j≠some i then K (Sum.inl i) (Sum.inr j)-P (Sum.inl i) (Sum.inr j) else 0)≤C):
    londonDefectCross home P-C≤londonDefectCross home K:=by
  rw [actual_london_defect_cross_split home P hP,actual_london_defect_cross_split home K hK]
  have hn:(∑i:I,∑k:I,if i≠k then P (Sum.inl i) (Sum.inl k) else 0)≤
      ∑i:I,∑k:I,if i≠k then K (Sum.inl i) (Sum.inl k) else 0:=by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro k _
    split <;> simp [*]
  have he:(∑j:J,∑k:J,if londonDefectCell home (Sum.inr j)≠londonDefectCell home (Sum.inr k) then P (Sum.inr j) (Sum.inr k) else 0)≤
      ∑j:J,∑k:J,if londonDefectCell home (Sum.inr j)≠londonDefectCell home (Sum.inr k) then K (Sum.inr j) (Sum.inr k) else 0:=by
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro k _
    split <;> simp [*]
  have hl:(∑i:I,∑j:J,if home j≠some i then K (Sum.inl i) (Sum.inr j) else 0)-
      (∑i:I,∑j:J,if home j≠some i then P (Sum.inl i) (Sum.inr j) else 0)≤C:=by
    rw [←Finset.sum_sub_distrib]
    simp only [←Finset.sum_sub_distrib]
    convert hLoss using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hh:home j≠some i <;> simp [hh]
  linarith only [hn,he,hl]

#print axioms actual_london_defect_cell_cross
#print axioms actual_london_defect_cross_split
#print axioms actual_london_defect_cross_comparison
end
end LondonLower
