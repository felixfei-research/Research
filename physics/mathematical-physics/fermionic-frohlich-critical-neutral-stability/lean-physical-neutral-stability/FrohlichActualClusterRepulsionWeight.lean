import FrohlichActualClusterFiniteKinetic
/-! Exact decomposition of the original ordered physical Coulomb weight
on a separated union of electronic label types. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]

theorem repulsion_weight_full_sum {I:Type*}[Fintype I][DecidableEq I](X:I→PhysSpace):
    repulsionWeight X=∑i:I,∑j:I,(dist (X i) (X j))⁻¹:=by
  unfold repulsionWeight
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp

theorem repulsion_weight_perm {I:Type*}[Fintype I][DecidableEq I](X:I→PhysSpace)(π:Equiv.Perm I):
    repulsionWeight (X∘π)=repulsionWeight X:=by
  simp only [repulsion_weight_full_sum,Function.comp_apply]
  have H(i:I):∑j:I,(dist (X (π i)) (X (π j)))⁻¹=∑j:I,(dist (X (π i)) (X j))⁻¹:=
    Equiv.sum_comp π (fun j=>(dist (X (π i)) (X j))⁻¹)
  simp_rw [H]
  exact Equiv.sum_comp π (fun i=>∑j:I,(dist (X i) (X j))⁻¹)

theorem repulsion_weight_translate {I:Type*}[Fintype I][DecidableEq I](X:I→PhysSpace)(z:PhysSpace):
    repulsionWeight (fun i=>z+X i)=repulsionWeight X:=by
  simp only [repulsion_weight_full_sum,dist_add_left]

theorem repulsion_weight_cluster_split (X:(ι⊕κ)→PhysSpace)(z:PhysSpace):
    repulsionWeight X=repulsionWeight (X∘Sum.inl)+
      repulsionWeight (fun j=>X (Sum.inr j)-z)+
      actualClusterCrossRepulsion (X∘Sum.inl) (fun j=>X (Sum.inr j)-z) z:=by
  have hR:repulsionWeight (fun j:κ=>X (Sum.inr j)-z)=repulsionWeight (X∘Sum.inr):=by
    simp only [repulsion_weight_full_sum,dist_sub_right,Function.comp_apply]
  rw [hR]
  unfold actualClusterCrossRepulsion
  simp only [repulsion_weight_full_sum,Fintype.sum_sum_type,Finset.sum_add_distrib,Function.comp_apply,add_sub_cancel]
  have H:(∑i:κ,∑j:ι,(dist (X (Sum.inr i)) (X (Sum.inl j)))⁻¹)=
    ∑i:ι,∑j:κ,(dist (X (Sum.inl i)) (X (Sum.inr j)))⁻¹:=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [dist_comm]
  rw [H]
  ring

theorem repulsion_weight_cluster_bound (X:(ι⊕κ)→PhysSpace)(z:PhysSpace)(R S:ℝ)
    (hX:∀i:ι,‖X (Sum.inl i)‖≤R)(hY:∀j:κ,‖X (Sum.inr j)-z‖≤S)(hd:0<‖z‖-R-S):
    repulsionWeight (X∘Sum.inl)+repulsionWeight (fun j:κ=>X (Sum.inr j)-z)≤repulsionWeight X∧
    repulsionWeight X≤repulsionWeight (X∘Sum.inl)+repulsionWeight (fun j:κ=>X (Sum.inr j)-z)+
      2*(Fintype.card ι:ℝ)*(Fintype.card κ:ℝ)*(‖z‖-R-S)⁻¹:=by
  rw [repulsion_weight_cluster_split X z]
  obtain ⟨h₁,h₂⟩:=actual_cluster_cross_repulsion_bound (X∘Sum.inl) (fun j:κ=>X (Sum.inr j)-z) z R S hX hY hd
  constructor <;> linarith
end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.repulsion_weight_cluster_split
#print axioms NeutralFrohlichFock.repulsion_weight_cluster_bound
