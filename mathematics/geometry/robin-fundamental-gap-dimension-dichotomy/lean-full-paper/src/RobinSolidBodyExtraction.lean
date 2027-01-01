import RobinCompactBodyExtraction
import RobinHausdorffConvexLimit
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 800000
theorem solid_body_subsequence (A : Region dim) (D : ℕ→Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) {c : Point dim} {r : ℝ} (hr : 0<r)
    (hb : ∀ n,ball c r⊆(D n).carrier) :
    ∃ K : Region dim,ball c r⊆K.carrier ∧ K.carrier⊆A.carrier ∧
      ∃ φ : ℕ→ℕ,StrictMono φ ∧
        Tendsto (fun n=>hausdorffDist (closure (D (φ n)).carrier) (closure K.carrier)) atTop (𝓝 0) := by
  obtain ⟨L,hL,hLn,hLA,φ,hφ,hlim⟩ := compact_subset_hausdorff_subsequence (closure A.carrier)
    A.compactClosure (fun n=>closure (D n).carrier) (fun n=>(D n).compactClosure)
    (fun n=>(D n).nonempty.closure) (fun n=>closure_mono (hDA n))
  have hc := compact_convex_hausdorff_limit (fun n=>closure (D (φ n)).carrier) L
    (fun n=>(D (φ n)).compactClosure) (fun n=>(D (φ n)).nonempty.closure)
    (fun n=>(D (φ n)).convex.closure) hL hLn hlim
  have hball : ball c r⊆L := hausdorff_common_subset (fun n=>closure (D (φ n)).carrier) L
    (fun n=>(D (φ n)).compactClosure) (fun n=>(D (φ n)).nonempty.closure) hL hLn hlim
    (fun n=>(hb (φ n)).trans subset_closure)
  have hbi : ball c r⊆interior L := interior_maximal hball isOpen_ball
  let K : Region dim := ⟨interior L,isOpen_interior,hL.isBounded.subset interior_subset,hc.interior,
    ⟨c,hbi (mem_ball_self hr)⟩⟩
  have hCl : closure K.carrier=L := by
    change closure (interior L)=L
    rw [hc.closure_interior_eq_closure_of_nonempty_interior K.nonempty,hL.isClosed.closure_eq]
  refine ⟨K,hbi,?_,φ,hφ,?_⟩
  · have H := interior_mono hLA
    change interior L⊆A.carrier
    rwa [A.interiorClosure] at H
  rw [hCl]
  exact hlim
#print axioms solid_body_subsequence
end RobinFull
