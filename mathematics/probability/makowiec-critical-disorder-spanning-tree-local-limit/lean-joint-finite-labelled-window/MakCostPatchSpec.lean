import MakCanonicalRelabel
import MakFiniteNetwork

open MeasureTheory Set Finset Filter
open scoped Topology
namespace MakWindow
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A single unmarked cost-window correspondence. Its data are only the
actual vertex balls and original pair costs; no sampled tree appears. -/
structure CostPatch (V : Type*) where
  vertices : Finset V
  adjacent : V → V → Prop
  cost : V → V → ℝ

def CostPatch.matches {U V : Type*} [DecidableEq V]
    (A : CostPatch U) (B : CostPatch V) (e : U ↪ V) (δ : ℝ) : Prop :=
  (∀ b, b∈B.vertices ↔ ∃ a∈A.vertices, e a=b) ∧
    ∀ a∈A.vertices, ∀ a'∈A.vertices,
      (A.adjacent a a' ↔ B.adjacent (e a) (e a')) ∧
      (A.adjacent a a' → |A.cost a a' - B.cost (e a) (e a')|≤δ)

noncomputable def completeCostPatch {V : Type*} [Fintype V] [DecidableEq V]
    (U : Sym2 V→ℝ) (S : ℝ) (r : ℕ) (v : V) : CostPatch V :=
  { vertices := walkBall (completeCutGraph U S) r v
    adjacent := (completeCutGraph U S).Adj
    cost := fun i j => U s(i,j) }

open Classical in
noncomputable def pwitCostPatch (gaps : PWVertex→ℕ→ℝ)
    (h : ∀ v, Tendsto (fun k => pwCost gaps (v,k)) atTop atTop)
    (S : ℝ) (r : ℕ) (o : PWVertex) : CostPatch PWVertex :=
  { vertices := actualWindowBall (pwCostGraph gaps S) (pwCostGraph_localfinite gaps S h) r o
    adjacent := (pwCostGraph gaps S).Adj
    cost := fun i j =>
      if h : ∃ e : PWEdge, pwHead e=i ∧ pwTail e=j ∨ pwTail e=i ∧ pwHead e=j
      then pwCost gaps (Classical.choose h)
      else 0 }

/-- Product charts do not impose the convergence of an operator or law.
They are the original local unmarked model, as required by the cutoff
proof, with many radius/threshold charts handled by prefix selection. -/
def matchedPrefix {V : Type*}
    (A : ℕ→CostPatch V) (B : ℕ→CostPatch PWVertex) (e : V ↪ PWVertex)
    (r : V) (r₀ : PWVertex) (m : ℕ) : Prop :=
  e r = r₀ ∧ ∀ k ≤ m, (A k).matches (B k) e (1/((m:ℝ)+1))

theorem CostPatch.matches_mono {U V : Type*} [DecidableEq V]
    (A : CostPatch U) (B : CostPatch V) (e : U ↪ V) {δ δ' : ℝ} (hδ : δ≤δ')
    (h : A.matches B e δ) : A.matches B e δ' := by
  exact ⟨h.1,fun a ha a' ha' => ⟨(h.2 a ha a' ha').1,fun h' =>
    ((h.2 a ha a' ha').2 h').trans hδ⟩⟩

theorem matchedPrefix_mono {V : Type*}
    (A : ℕ→CostPatch V) (B : ℕ→CostPatch PWVertex) (e : V ↪ PWVertex)
    (r : V) (r₀ : PWVertex) {m m' : ℕ} (hmm : m≤m')
    (h : matchedPrefix A B e r r₀ m') : matchedPrefix A B e r r₀ m := by
  refine ⟨h.1,fun k hk => ?_⟩
  apply CostPatch.matches_mono _ _ _ _ (h.2 k (hk.trans hmm))
  apply one_div_le_one_div_of_le (by positivity)
  exact add_le_add_right (Nat.cast_le.mpr hmm) _

end MakWindow
