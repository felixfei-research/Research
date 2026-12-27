import FrohlichActualClusterFiniteKinetic
/-! Exact insertion permutations for the physical adjacent Fock pairing.
The inserted position is first in the chosen cluster, with all old
phonon labels transported by their original permutation. -/
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {k a b:ℕ}

def clusterInsertPerm (pivot:Fin (k+1))(τ:Equiv.Perm (Fin k)):Equiv.Perm (Fin (k+1)) where
  toFun:=Fin.succAboveCases pivot 0 (fun i=>(τ i).succ)
  invFun:=Fin.cases pivot (fun i=>pivot.succAbove (τ.symm i))
  left_inv:=by
    intro j
    refine Fin.succAboveCases (α:=fun j=>Fin.cases pivot (fun i=>pivot.succAbove (τ.symm i)) (Fin.succAboveCases pivot 0 (fun i=>(τ i).succ) j)=j) pivot ?_ ?_ j
    · simp
    · intro i;simp
  right_inv:=by
    intro j
    refine Fin.cases ?_ (fun i=>?_) j
    · simp
    · simp

theorem cluster_insert_perm_pivot (pivot:Fin (k+1))(τ:Equiv.Perm (Fin k)):
    clusterInsertPerm pivot τ pivot=0:=by simp [clusterInsertPerm]
theorem cluster_insert_perm_other (pivot:Fin (k+1))(τ:Equiv.Perm (Fin k))(i:Fin k):
    clusterInsertPerm pivot τ (pivot.succAbove i)=(τ i).succ:=by simp [clusterInsertPerm]

theorem cluster_insert_cons (pivot:Fin (k+1))(τ:Equiv.Perm (Fin k))(t:Sector k)(y:PhysSpace):
    (Fin.cons y t)∘clusterInsertPerm pivot τ=Fin.insertNth (α:=fun _=>PhysSpace) pivot y (t∘τ):=by
  funext j
  refine Fin.succAboveCases (α:=fun j=>((Fin.cons y t)∘clusterInsertPerm pivot τ) j=Fin.insertNth (α:=fun _=>PhysSpace) pivot y (t∘τ) j) pivot ?_ ?_ j
  · simp [cluster_insert_perm_pivot]
  · intro i;simp [cluster_insert_perm_other]

def clusterLeftInsertChart (a b:ℕ):Fin ((a+1)+b)≃Fin ((a+b)+1):=
  finCongr (by omega)
def clusterRightInsertChart (a b:ℕ):Fin (a+(b+1))≃Fin ((a+b)+1):=
  finCongr (by omega)

def clusterLeftInsertPerm (τ:Equiv.Perm (Fin (a+b))):Equiv.Perm (Fin ((a+1)+b)):=
  (clusterLeftInsertChart a b).trans ((clusterInsertPerm 0 τ).trans (clusterLeftInsertChart a b).symm)

def clusterRightPivot (a b:ℕ):Fin ((a+b)+1):=⟨a,by omega⟩

def clusterRightInsertPerm (τ:Equiv.Perm (Fin (a+b))):Equiv.Perm (Fin (a+(b+1))):=
  (clusterRightInsertChart a b).trans ((clusterInsertPerm (clusterRightPivot a b) τ).trans (clusterRightInsertChart a b).symm)

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_insert_cons
