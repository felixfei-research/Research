import FrohlichActualClusterInsertPerm
/-! The insertion permutation aligns both original localized sectors
with the actual adjacent-sector canonical cluster coordinates. -/
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{a b:ℕ}

def clusterLeftInsertPoint (p:PhysicalJointSpace (ι⊕κ) (a+b))(y:PhysSpace):PhysicalJointSpace (ι⊕κ) ((a+1)+b):=
  (p.1,(Fin.cons (α:=fun _=>PhysSpace) y p.2)∘clusterLeftInsertChart a b)
def clusterRightInsertPoint (p:PhysicalJointSpace (ι⊕κ) (a+b))(y:PhysSpace):PhysicalJointSpace (ι⊕κ) (a+(b+1)):=
  (p.1,(Fin.cons (α:=fun _=>PhysSpace) y p.2)∘clusterRightInsertChart a b)

theorem cluster_left_chart_zero:
    clusterLeftInsertChart a b (Fin.castAdd b (0:Fin (a+1)))=0:=by apply Fin.ext;rfl
theorem cluster_left_chart_succ (i:Fin a):
    clusterLeftInsertChart a b (Fin.castAdd b i.succ)=(Fin.castAdd b i).succ:=by apply Fin.ext;rfl
theorem cluster_left_chart_right (j:Fin b):
    clusterLeftInsertChart a b (Fin.natAdd (a+1) j)=(Fin.natAdd a j).succ:=by apply Fin.ext;change a+1+j.val=a+j.val+1;omega

theorem cluster_right_chart_left (i:Fin a):
    clusterRightInsertChart a b (Fin.castAdd (b+1) i)=
      (clusterRightPivot a b).succAbove (Fin.castAdd b i):=by
  rw [Fin.succAbove_of_castSucc_lt _ _ (by change i.val<a;exact i.isLt)]
  apply Fin.ext;rfl
theorem cluster_right_chart_pivot:
    clusterRightInsertChart a b (Fin.natAdd a (0:Fin (b+1)))=clusterRightPivot a b:=by
  apply Fin.ext;change a+0=a;omega
theorem cluster_right_chart_succ (j:Fin b):
    clusterRightInsertChart a b (Fin.natAdd a j.succ)=
      (clusterRightPivot a b).succAbove (Fin.natAdd a j):=by
  rw [Fin.succAbove_of_le_castSucc _ _ (by change a≤a+j.val;omega)]
  apply Fin.ext;change a+(j.val+1)=a+j.val+1;omega

theorem cluster_left_insert_chart_perm (τ:Equiv.Perm (Fin (a+b)))(i:Fin ((a+1)+b)):
    clusterLeftInsertChart a b (clusterLeftInsertPerm τ i)=clusterInsertPerm 0 τ (clusterLeftInsertChart a b i):=by
  simp [clusterLeftInsertPerm]
theorem cluster_right_insert_chart_perm (τ:Equiv.Perm (Fin (a+b)))(i:Fin (a+(b+1))):
    clusterRightInsertChart a b (clusterRightInsertPerm τ i)=clusterInsertPerm (clusterRightPivot a b) τ (clusterRightInsertChart a b i):=by
  simp [clusterRightInsertPerm]

theorem cluster_left_insert_aligned_left (p:PhysicalJointSpace (ι⊕κ) (a+b))(y:PhysSpace)(g:ClusterPermGroup ι κ a b):
    clusterLeftPoint (a:=a+1) (b:=b) (physicalJointPerm g.1 (clusterLeftInsertPerm g.2) (clusterLeftInsertPoint p y))=
      ((clusterLeftPoint (physicalJointPerm g.1 g.2 p)).1,Fin.cons (α:=fun _=>PhysSpace) y (clusterLeftPoint (physicalJointPerm g.1 g.2 p)).2):=by
  apply Prod.ext
  · rfl
  · funext i
    change Fin.cons (α:=fun _=>PhysSpace) y p.2 (clusterLeftInsertChart a b (clusterLeftInsertPerm g.2 (Fin.castAdd b i)))=_
    rw [cluster_left_insert_chart_perm]
    refine Fin.cases ?_ (fun j=>?_) i
    · rw [cluster_left_chart_zero,cluster_insert_perm_pivot,Fin.cons_zero];rfl
    · rw [cluster_left_chart_succ]
      have H:(Fin.castAdd b j).succ=(0:Fin ((a+b)+1)).succAbove (Fin.castAdd b j):=by simp
      rw [H,cluster_insert_perm_other,Fin.cons_succ]
      rfl

theorem cluster_left_insert_aligned_right (p:PhysicalJointSpace (ι⊕κ) (a+b))(y z:PhysSpace)(g:ClusterPermGroup ι κ a b):
    clusterRightPoint (a:=a+1) (b:=b) z (physicalJointPerm g.1 (clusterLeftInsertPerm g.2) (clusterLeftInsertPoint p y))=
      clusterRightPoint z (physicalJointPerm g.1 g.2 p):=by
  apply Prod.ext
  · rfl
  · funext j
    change Fin.cons (α:=fun _=>PhysSpace) y p.2 (clusterLeftInsertChart a b (clusterLeftInsertPerm g.2 (Fin.natAdd (a+1) j)))-z=_
    rw [cluster_left_insert_chart_perm,cluster_left_chart_right]
    have H:(Fin.natAdd a j).succ=(0:Fin ((a+b)+1)).succAbove (Fin.natAdd a j):=by simp
    rw [H,cluster_insert_perm_other,Fin.cons_succ]
    rfl

theorem cluster_right_insert_aligned_left (p:PhysicalJointSpace (ι⊕κ) (a+b))(y:PhysSpace)(g:ClusterPermGroup ι κ a b):
    clusterLeftPoint (a:=a) (b:=b+1) (physicalJointPerm g.1 (clusterRightInsertPerm g.2) (clusterRightInsertPoint p y))=
      clusterLeftPoint (physicalJointPerm g.1 g.2 p):=by
  apply Prod.ext
  · rfl
  · funext i
    change Fin.cons (α:=fun _=>PhysSpace) y p.2 (clusterRightInsertChart a b (clusterRightInsertPerm g.2 (Fin.castAdd (b+1) i)))=_
    rw [cluster_right_insert_chart_perm,cluster_right_chart_left,cluster_insert_perm_other,Fin.cons_succ]
    rfl

theorem cluster_right_insert_aligned_right (p:PhysicalJointSpace (ι⊕κ) (a+b))(y z:PhysSpace)(g:ClusterPermGroup ι κ a b):
    clusterRightPoint (a:=a) (b:=b+1) z (physicalJointPerm g.1 (clusterRightInsertPerm g.2) (clusterRightInsertPoint p y))=
      ((clusterRightPoint z (physicalJointPerm g.1 g.2 p)).1,Fin.cons (α:=fun _=>PhysSpace) (y-z) (clusterRightPoint z (physicalJointPerm g.1 g.2 p)).2):=by
  apply Prod.ext
  · rfl
  · funext j
    change Fin.cons (α:=fun _=>PhysSpace) y p.2 (clusterRightInsertChart a b (clusterRightInsertPerm g.2 (Fin.natAdd a j)))-z=_
    rw [cluster_right_insert_chart_perm]
    refine Fin.cases ?_ (fun i=>?_) j
    · rw [cluster_right_chart_pivot,cluster_insert_perm_pivot,Fin.cons_zero];rfl
    · rw [cluster_right_chart_succ,cluster_insert_perm_other,Fin.cons_succ]
      rfl

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_left_insert_aligned_left
#print axioms NeutralFrohlichFock.cluster_right_insert_aligned_right
