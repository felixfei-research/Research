import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace ChenDokovic
open scoped BigOperators
open Set

private def hullWith {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Set E) (n : ℕ) : Set E :=
  (fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i) ''
    (stdSimplex ℝ (Fin n) ×ˢ (Set.univ.pi fun _ => s))

private theorem compact_hullWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : IsCompact s) (n : ℕ) : IsCompact (hullWith s n) := by
  unfold hullWith
  refine ((isCompact_stdSimplex _).prod (isCompact_univ_pi fun _ => hs)).image ?_
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)

/-- The set of finite convex mixtures of a compact atom family is compact,
with no closure inserted. Carathéodory gives a uniform support bound. -/
theorem exact_compact_convexHull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  let N := Module.finrank ℝ E+2
  have he : convexHull ℝ s = ⋃ n : Fin N, hullWith s n.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι,_,v,w,hvs,ha,hw,hw1,hx1⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let n := Fintype.card ι
      have hn : n<N := by
        have hh := ha.card_le_finrank_succ
        have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range v)) ≤ Module.finrank ℝ E :=
          Submodule.finrank_le _
        dsimp [n,N]
        omega
      let e : ι ≃ Fin n := Fintype.equivFin ι
      refine mem_iUnion.mpr ⟨⟨n,hn⟩,⟨(w ∘ e.symm,v ∘ e.symm),⟨?_,?_⟩,?_⟩⟩
      · exact ⟨fun j => (hw _).le,by simpa only [Function.comp_apply, Equiv.sum_comp] using hw1⟩
      · exact fun j _ => hvs (Set.mem_range_self _)
      · change (∑ j : Fin n, w (e.symm j) • v (e.symm j)) = x
        exact (e.symm.sum_comp (fun z : ι => w z • v z)).trans hx1
    · intro hx
      obtain ⟨n,⟨⟨a,v⟩,⟨hw,hv⟩,he⟩⟩ := mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype a v hw.1 hw.2
        (fun i => hv i (Set.mem_univ i)) he
  rw [he]
  exact isCompact_iUnion fun n => compact_hullWith hs n.val

/-- Separation in a finite moment space: an actual convex-mixture member,
not merely a point in the closure, is characterized by its affine tests. -/
theorem convexHull_iff_affine_tests {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) (x : E) :
    x ∈ convexHull ℝ s ↔
      ∀ (L : E →L[ℝ] ℝ) (b : ℝ), (∀ y ∈ s, 0 ≤ b-L y) → 0 ≤ b-L x := by
  constructor
  · intro hx L b h
    have hc : Convex ℝ {y : E | L y ≤ b} := convex_halfSpace_le L.toLinearMap.isLinear b
    have hh := convexHull_min (show s ⊆ {y : E | L y ≤ b}
      from fun y hy => sub_nonneg.mp (h y hy)) hc hx
    exact sub_nonneg.mpr hh
  · intro h
    by_contra hn
    obtain ⟨L,b,hL,hb⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ s) (exact_compact_convexHull hs).isClosed hn
    have hh := h L b (fun y hy => sub_nonneg.mpr (hL y (subset_convexHull ℝ s hy)).le)
    exact not_lt_of_ge (sub_nonneg.mp hh) hb

#print axioms exact_compact_convexHull
#print axioms convexHull_iff_affine_tests
end ChenDokovic
