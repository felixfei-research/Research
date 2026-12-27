import FrohlichActualClusterInsertAlign
/-! Physical support alignment is independent of the wavefunction
value, so an inserted reference term may vanish without altering the
partition compatibility argument. -/
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{a b q:ℕ}

def clusterAlignedSupport (z:PhysSpace)(R S:ℝ)(p:PhysicalJointSpace (ι⊕κ) (a+b)):Prop:=
    (∀i:ι,‖p.1 (Sum.inl i)‖≤R)∧(∀j:κ,‖p.1 (Sum.inr j)-z‖≤S)∧
    (∀i:Fin a,‖p.2 (Fin.castAdd b i)‖≤R)∧(∀j:Fin b,‖p.2 (Fin.natAdd a j)-z‖≤S)

theorem cluster_alignment_blocks (z:PhysSpace)(R S:ℝ)(hd:0<‖z‖-R-S)
    (u:PhysicalJointSpace (ι⊕κ) (a+b))(h:ClusterPermGroup ι κ a b)
    (hU:clusterAlignedSupport z R S u)(hV:clusterAlignedSupport z R S (physicalJointPerm h.1 h.2 u)):
    h∈clusterBlocks ι κ a b:=by
  obtain ⟨L,R',A,B⟩:=hU
  obtain ⟨L',R'',A',B'⟩:=hV
  have hD:=cluster_balls_disjoint z R S hd
  obtain ⟨σ,τ,hE⟩:=cluster_block_perm_of_disjoint _ _ hD u.1 h.1 L R' L' R''
  let e:Fin a⊕Fin b≃Fin (a+b):=finSumFinEquiv
  let π:Equiv.Perm (Fin a⊕Fin b):=e.trans (h.2.trans e.symm)
  let Y:Fin a⊕Fin b→PhysSpace:=u.2∘e
  have hA(i:Fin a):Y (Sum.inl i)∈{x:PhysSpace|‖x‖≤R}:=by
    simpa [Y,e,finSumFinEquiv_apply_left] using A i
  have hB(j:Fin b):Y (Sum.inr j)∈{x:PhysSpace|‖x-z‖≤S}:=by
    simpa [Y,e,finSumFinEquiv_apply_right] using B j
  have hA'(i:Fin a):Y (π (Sum.inl i))∈{x:PhysSpace|‖x‖≤R}:=by
    simpa [Y,π,e,physicalJointPerm,finSumFinEquiv_apply_left] using A' i
  have hB'(j:Fin b):Y (π (Sum.inr j))∈{x:PhysSpace|‖x-z‖≤S}:=by
    simpa [Y,π,e,physicalJointPerm,finSumFinEquiv_apply_right] using B' j
  obtain ⟨η,ξ,hP⟩:=cluster_block_perm_of_disjoint _ _ hD Y π hA hB hA' hB'
  have hP':h.2=clusterPhononBlock η ξ:=by
    apply Equiv.ext
    intro i
    have H:=congrArg (fun e' : Equiv.Perm (Fin a⊕Fin b)=>e (e' (e.symm i))) hP
    simpa [π,e,clusterPhononBlock] using H
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,σ,τ,η,ξ,Prod.ext hE hP'⟩

theorem cluster_left_insert_alignment (z:PhysSpace)(R S:ℝ)(p:PhysicalJointSpace (ι⊕κ) (a+b))
    (y:PhysSpace)(g:ClusterPermGroup ι κ a b)(hY:‖y‖≤R)
    (hU:clusterAlignedSupport z R S (physicalJointPerm g.1 g.2 p)):
    clusterAlignedSupport z R S (physicalJointPerm g.1 (clusterLeftInsertPerm g.2) (clusterLeftInsertPoint p y)):=by
  obtain ⟨L,R',A,B⟩:=hU
  refine ⟨L,R',?_,?_⟩
  · intro i
    have H:=congrArg (fun p:PhysicalJointSpace ι (a+1)=>p.2 i) (cluster_left_insert_aligned_left p y g)
    change ‖(physicalJointPerm g.1 (clusterLeftInsertPerm g.2) (clusterLeftInsertPoint p y)).2 (Fin.castAdd b i)‖≤R
    change (physicalJointPerm g.1 (clusterLeftInsertPerm g.2) (clusterLeftInsertPoint p y)).2 (Fin.castAdd b i)=_ at H
    rw [H]
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa
    · simpa [clusterLeftPoint] using A j
  · intro j
    have H:=congrArg (fun p:PhysicalJointSpace κ b=>p.2 j) (cluster_left_insert_aligned_right p y z g)
    change (physicalJointPerm g.1 (clusterLeftInsertPerm g.2) (clusterLeftInsertPoint p y)).2 (Fin.natAdd (a+1) j)-z=_ at H
    rw [H]
    exact B j

theorem cluster_right_insert_alignment (z:PhysSpace)(R S:ℝ)(p:PhysicalJointSpace (ι⊕κ) (a+b))
    (y:PhysSpace)(g:ClusterPermGroup ι κ a b)(hY:‖y-z‖≤S)
    (hU:clusterAlignedSupport z R S (physicalJointPerm g.1 g.2 p)):
    clusterAlignedSupport z R S (physicalJointPerm g.1 (clusterRightInsertPerm g.2) (clusterRightInsertPoint p y)):=by
  obtain ⟨L,R',A,B⟩:=hU
  refine ⟨L,R',?_,?_⟩
  · intro i
    have H:=congrArg (fun p:PhysicalJointSpace ι a=>p.2 i) (cluster_right_insert_aligned_left p y g)
    change (physicalJointPerm g.1 (clusterRightInsertPerm g.2) (clusterRightInsertPoint p y)).2 (Fin.castAdd (b+1) i)=_ at H
    rw [H]
    exact A i
  · intro j
    have H:=congrArg (fun p:PhysicalJointSpace κ (b+1)=>p.2 j) (cluster_right_insert_aligned_right p y z g)
    change (physicalJointPerm g.1 (clusterRightInsertPerm g.2) (clusterRightInsertPoint p y)).2 (Fin.natAdd a j)-z=_ at H
    rw [H]
    refine Fin.cases ?_ (fun i=>?_) j
    · simpa
    · simpa [clusterRightPoint] using B i

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_alignment_blocks
#print axioms NeutralFrohlichFock.cluster_left_insert_alignment
#print axioms NeutralFrohlichFock.cluster_right_insert_alignment
