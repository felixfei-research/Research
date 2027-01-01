import RobinSolidShapeContinuity
import Mathlib.Topology.MetricSpace.Closeds
noncomputable section
open Set Filter MeasureTheory Metric TopologicalSpace
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 800000
theorem compact_subset_hausdorff_subsequence (B : Set (Point dim)) (hB : IsCompact B) (S : ℕ→Set (Point dim))
    (hS : ∀ n,IsCompact (S n)) (hSn : ∀ n,(S n).Nonempty) (hSB : ∀ n,S n⊆B) :
    ∃ K : Set (Point dim),IsCompact K ∧ K.Nonempty ∧ K⊆B ∧
      ∃ φ : ℕ→ℕ,StrictMono φ ∧ Tendsto (fun n=>hausdorffDist (S (φ n)) K) atTop (𝓝 0) := by
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let T (n : ℕ) : NonemptyCompacts B :=
    ⟨⟨Subtype.val ⁻¹' S n,((hS n).isClosed.preimage continuous_subtype_val).isCompact⟩,
      by obtain ⟨x,hx⟩:=hSn n; exact ⟨⟨x,hSB n hx⟩,hx⟩⟩
  obtain ⟨K,hK,φ,hφ,hlim⟩ := (isCompact_univ : IsCompact (Set.univ : Set (NonemptyCompacts B))).isSeqCompact
    (fun n=>Set.mem_univ (T n))
  let C : Set (Point dim) := Subtype.val '' (K : Set B)
  refine ⟨C,K.isCompact.image continuous_subtype_val,K.nonempty.image _,?_,φ,hφ,?_⟩
  · rintro x ⟨y,hy,rfl⟩
    exact y.property
  have H : Tendsto (fun n=>dist (T (φ n)) K) atTop (𝓝 (dist K K)) := hlim.dist tendsto_const_nhds
  rw [dist_self] at H
  have he (n : ℕ) : dist (T (φ n)) K=hausdorffDist (S (φ n)) C := by
    rw [NonemptyCompacts.dist_eq,←hausdorffDist_image isometry_subtype_coe]
    congr 1
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,hSB (φ n) hx⟩,hx,rfl⟩
  simpa only [he] using H
#print axioms compact_subset_hausdorff_subsequence
end RobinFull
