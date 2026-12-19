import MakGraphVariational
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.ContinuousOn

open Set Filter Finset
open scoped Topology InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

def RationalTest (V : Type*) := Σ s : Finset V, {i // i∈s} → ℚ

instance [Countable V] : Countable (RationalTest V) := by
  unfold RationalTest
  infer_instance

noncomputable def graphFromReal (N : Network V E) (s : Finset V)
    (a : {i // i∈s}→ℝ) : L2 V×L2 E :=
  ∑ i : {i // i∈s}, a i • (vertexDelta i.val,edgeColumn N i.val)

noncomputable def graphFromRat (N : Network V E) (a : RationalTest V) : L2 V×L2 E :=
  graphFromReal N a.1 (fun i => (a.2 i:ℝ))

theorem graphFromReal_in_graph (N : Network V E) (s : Finset V) (a) :
    graphFromReal N s a ∈ graph N := by
  unfold graphFromReal
  exact sum_mem fun i _ => (graph N).smul_mem _ (edgeColumn_pair N i.val)

theorem graphFromReal_continuous (N : Network V E) (s : Finset V) :
    Continuous (graphFromReal N s) := by
  unfold graphFromReal
  exact continuous_finset_sum _ (fun i _ => (continuous_apply i).smul continuous_const)

theorem graphFromReal_value (N : Network V E) (s : Finset V) (a : {i // i∈s}→ℝ) (j : V) :
    (graphFromReal N s a).1 j = if hj : j∈s then a ⟨j,hj⟩ else 0 := by
  classical
  unfold graphFromReal
  simp only [Prod.fst_sum,Prod.smul_fst,lp.coeFn_sum,lp.coeFn_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,vertexDelta,lp.single_apply,Pi.single_apply,mul_ite,mul_one,mul_zero]
  split_ifs with hj
  · rw [sum_eq_single ⟨j,hj⟩]
    · simp
    · intro i hi hne
      have h : i.val ≠ j := fun h => hne (Subtype.ext h)
      simp [h,Ne.symm h]
    · simp
  · apply sum_eq_zero
    intro i _
    have h : i.val ≠ j := fun h => hj (h ▸ i.property)
    simp [h,Ne.symm h]

theorem graphFromReal_reconstruct (N : Network V E) (z : L2 V×L2 E) (hz : z ∈ graph N)
    (s : Finset V) (hS : ∀ j∉s,z.1 j=0) :
    graphFromReal N s (fun i => z.1 i.val)=z := by
  let q := graphFromReal N s (fun i => z.1 i.val)
  have hq : q∈graph N := graphFromReal_in_graph _ _ _
  have h1 : q.1=z.1 := by
    ext i
    change (graphFromReal N s (fun j => z.1 j.val)).1 i=z.1 i
    rw [graphFromReal_value]
    split_ifs with hi
    · rfl
    · exact (hS i hi).symm
  apply Prod.ext h1
  ext e
  have h := hq e
  change q.2 e = edgeGrad N q.1 e at h
  rw [h,h1]
  exact (hz e).symm

theorem rational_graph_core (N : Network V E) :
    closure (range (graphFromRat N)) = graph N := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (graph_closed N)
    rintro _ ⟨a,rfl⟩
    exact graphFromReal_in_graph _ _ _
  · rw [graph_eq_closure_finite]
    apply closure_minimal _ isClosed_closure
    intro z hz
    let s := hz.2.toFinset
    let f : {i // i∈s}→ℝ := fun i => z.1 i.val
    have hrep : graphFromReal N s f = z :=
      graphFromReal_reconstruct N z hz.1 s (fun j hj =>
        Classical.not_not.mp (fun hn => hj ((Set.Finite.mem_toFinset hz.2).mpr hn)))
    have hDense : DenseRange (fun q : {i // i∈s}→ℚ => fun i => (q i:ℝ)) :=
      DenseRange.piMap (fun _ => Rat.denseRange_cast)
    have hAt : f∈closure (range (fun q : {i // i∈s}→ℚ => fun i => (q i:ℝ))) := hDense f
    rw [← hrep]
    apply closure_mono _ (image_closure_subset_closure_image (graphFromReal_continuous N s) ⟨f,hAt,rfl⟩)
    rintro _ ⟨a,⟨q,rfl⟩,rfl⟩
    exact ⟨⟨s,q⟩,rfl⟩

end MakWindow
