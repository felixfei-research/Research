import FrohlichActualClusterAdjacentOrbit
import FrohlichActualClusterCardinality
/-! The adjacent orbit normalization cancels the complete electron
and phonon permutation multiplicities, leaving the original actual
left/right annihilation coefficient. -/
noncomputable section
set_option maxHeartbeats 1300000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{a b:ℕ}

theorem cluster_left_block_card_ratio:
    ((clusterBlocks ι κ (a+1) b).card:ℝ)=((a:ℝ)+1)*(clusterBlocks ι κ a b).card:=by
  rw [cluster_blocks_card_exact,cluster_blocks_card_exact,Nat.factorial_succ]
  push_cast
  ring

theorem cluster_right_block_card_ratio:
    ((clusterBlocks ι κ a (b+1)).card:ℝ)=((b:ℝ)+1)*(clusterBlocks ι κ a b).card:=by
  rw [cluster_blocks_card_exact,cluster_blocks_card_exact,Nat.factorial_succ]
  push_cast
  ring

theorem cluster_left_group_card_ratio:
    (Fintype.card (ClusterPermGroup ι κ (a+1) b):ℝ)=((a:ℝ)+b+1)*(Fintype.card (ClusterPermGroup ι κ a b):ℝ):=by
  rw [cluster_group_card_exact,cluster_group_card_exact,show a+1+b=(a+b)+1 by omega,Nat.factorial_succ]
  push_cast
  ring

theorem cluster_right_group_card_ratio:
    (Fintype.card (ClusterPermGroup ι κ a (b+1)):ℝ)=((a:ℝ)+b+1)*(Fintype.card (ClusterPermGroup ι κ a b):ℝ):=by
  rw [cluster_group_card_exact,cluster_group_card_exact,show a+(b+1)=(a+b)+1 by omega,Nat.factorial_succ]
  push_cast
  ring

theorem cluster_coefficient_cancel (H G A K:ℝ)(hH:0<H)(hG:0<G)(hA:0<A)(hK:0<K):
    Real.sqrt K*(Real.sqrt (H*G))⁻¹*(Real.sqrt ((A*H)*(K*G)))⁻¹*(A*H)*G=Real.sqrt A:=by
  have h1:=Real.sqrt_pos.2 hH
  have h2:=Real.sqrt_pos.2 hG
  have h3:=Real.sqrt_pos.2 hA
  have h4:=Real.sqrt_pos.2 hK
  have hHG:0≤H*G:=by positivity
  rw [show A*H*(K*G)=A*K*(H*G) by ring,Real.sqrt_mul (by positivity:A*K≥0),Real.sqrt_mul hA.le]
  have h5:=Real.sqrt_pos.2 (mul_pos hH hG)
  field_simp
  nlinarith [Real.sq_sqrt hHG,Real.sq_sqrt hA.le,Real.sq_sqrt hK.le]

theorem cluster_left_field_coefficient:
    Real.sqrt ((a:ℝ)+b+1)*clusterNormalization ι κ a b*clusterNormalization ι κ (a+1) b*
      ((clusterBlocks ι κ (a+1) b).card:ℝ)*(Fintype.card (ClusterPermGroup ι κ a b):ℝ)=Real.sqrt ((a:ℝ)+1):=by
  unfold clusterNormalization
  rw [cluster_left_block_card_ratio,cluster_left_group_card_ratio]
  apply cluster_coefficient_cancel
  · exact_mod_cast (cluster_blocks_pos (ι:=ι) (κ:=κ) (a:=a) (b:=b))
  · exact_mod_cast (Fintype.card_pos (α:=ClusterPermGroup ι κ a b))
  · positivity
  · positivity

theorem cluster_right_field_coefficient:
    Real.sqrt ((a:ℝ)+b+1)*clusterNormalization ι κ a b*clusterNormalization ι κ a (b+1)*
      ((clusterBlocks ι κ a (b+1)).card:ℝ)*(Fintype.card (ClusterPermGroup ι κ a b):ℝ)=Real.sqrt ((b:ℝ)+1):=by
  unfold clusterNormalization
  rw [cluster_right_block_card_ratio,cluster_right_group_card_ratio]
  apply cluster_coefficient_cancel
  · exact_mod_cast (cluster_blocks_pos (ι:=ι) (κ:=κ) (a:=a) (b:=b))
  · exact_mod_cast (Fintype.card_pos (α:=ClusterPermGroup ι κ a b))
  · positivity
  · positivity

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_left_field_coefficient
#print axioms NeutralFrohlichFock.cluster_right_field_coefficient
