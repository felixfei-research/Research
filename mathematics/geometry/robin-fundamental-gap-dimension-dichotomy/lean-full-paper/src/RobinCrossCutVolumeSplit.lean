import RobinCrossCutRegion
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
set_option maxHeartbeats 800000
def headTailSplit (n : ℕ) : Point (n+1) ≃ᵐ ℝ × Point n :=
  (EuclideanSpace.measurableEquiv (Fin (n+1))).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (EuclideanSpace.measurableEquiv (Fin n)).symm))
theorem head_tail_split_preserves (n : ℕ) : MeasurePreserving (headTailSplit n) := by
  unfold headTailSplit
  exact ((MeasurePreserving.id volume).prod ((EuclideanSpace.volume_preserving_measurableEquiv (Fin n)).symm _)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) 0).comp
      (EuclideanSpace.volume_preserving_measurableEquiv (Fin (n+1))))
theorem head_tail_split_head (n : ℕ) (x : Point (n+1)) : (headTailSplit n x).1=x 0 := rfl
theorem head_tail_split_tail (n : ℕ) (x : Point (n+1)) (i : Fin n) : (headTailSplit n x).2 i=x i.succ := by
  change x ((0:Fin (n+1)).succAbove i)=_
  rw [Fin.succAbove_zero]
def crossBox (n : ℕ) (s : ℝ) : Set (Point n) := {z | ∀ i,|z i|<s}
def cornerCut (s a : ℝ) : Set (ℝ × ℝ) :=
  {z | |z.1|<s ∧ |z.2|<s ∧ |z.1+z.2|<2*s-a ∧ |z.1-z.2|<2*s-a}
def crossCutBox (k : ℕ) (s a : ℝ) : Set (Point (k+2)) :=
  {y | (∀ j : Fin (k+2),|y j|<s) ∧ |y 0+y 1|<2*s-a ∧ |y 0-y 1|<2*s-a}
theorem cross_box_measurable (n : ℕ) (s : ℝ) : MeasurableSet (crossBox n s) := by
  have H : crossBox n s=⋂ i : Fin n,{z | |z i|<s} := by ext z; simp [crossBox]
  rw [H]
  exact MeasurableSet.iInter fun i=>isOpen_lt (by fun_prop) continuous_const |>.measurableSet
theorem corner_cut_measurable (s a : ℝ) : MeasurableSet (cornerCut s a) := by
  have H : cornerCut s a=({z | |z.1|<s}∩{z | |z.2|<s})∩({z | |z.1+z.2|<2*s-a}∩{z | |z.1-z.2|<2*s-a}) := by
    ext z
    simp [cornerCut,and_assoc]
  rw [H]
  exact (((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)).inter
    ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))).measurableSet
def splitFirstTwo (k : ℕ) : Point (k+2) ≃ᵐ (ℝ×ℝ)×Point k :=
  (headTailSplit (k+1)).trans (((MeasurableEquiv.refl ℝ).prodCongr (headTailSplit k)).trans
    (MeasurableEquiv.prodAssoc : (ℝ×ℝ)×Point k ≃ᵐ ℝ×ℝ×Point k).symm)
theorem split_first_two_preserves (k : ℕ) : MeasurePreserving (splitFirstTwo k) := by
  unfold splitFirstTwo
  exact ((measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure (Point k))).symm _).comp
    (((MeasurePreserving.id volume).prod (head_tail_split_preserves k)).comp (head_tail_split_preserves (k+1)))
theorem split_first_two_set (k : ℕ) (s a : ℝ) :
    (splitFirstTwo k) ⁻¹' (cornerCut s a ×ˢ crossBox k s)=crossCutBox k s a := by
  ext y
  simp only [mem_preimage,mem_prod,cornerCut,crossBox,crossCutBox,mem_setOf_eq]
  have h0 : ((splitFirstTwo k y).1).1=y 0 := rfl
  have h1 : ((splitFirstTwo k y).1).2=y 1 := by
    change (headTailSplit (k+1) y).2 0=y 1
    rw [head_tail_split_tail]
    congr 1
  have hh (i : Fin k) : (splitFirstTwo k y).2 i=y i.succ.succ := by
    change (headTailSplit k (headTailSplit (k+1) y).2).2 i=_
    rw [head_tail_split_tail,head_tail_split_tail]
  simp_rw [h0,h1,hh,Fin.forall_fin_succ]
  tauto
#print axioms head_tail_split_preserves
#print axioms cross_box_measurable
#print axioms corner_cut_measurable
#print axioms split_first_two_preserves
#print axioms split_first_two_set
end RobinFull
