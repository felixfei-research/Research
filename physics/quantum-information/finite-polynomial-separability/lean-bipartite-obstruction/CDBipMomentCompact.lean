import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

open Set Filter
open scoped Topology
noncomputable section
namespace CDBipartite

/-- Inward positivity for every certificate follows from strict inward pointing on the
active unit certificates. It does not assume tangent cone preservation. -/
theorem compact_support_strict {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (l d : X→ℝ) (hl : Continuous l) (hd : Continuous d)
    (h0 : ∀ x∈K, 0≤l x) (hplus : ∀ x∈K, l x=0 → 0<d x) :
    ∃ e > (0:ℝ), ∀ η, 0<η → η<e → ∀ x∈K, 0≤l x+η*d x := by
  let B := K ∩ {x | d x ≤ 0}
  have hBC : IsCompact B := hK.inter_right (isClosed_le hd continuous_const)
  by_cases hB : B.Nonempty
  · obtain ⟨x0,hx0,hmin⟩ := hBC.exists_isMinOn hB hl.continuousOn
    obtain ⟨x1,hx1,hdmin⟩ := hBC.exists_isMinOn hB hd.continuousOn
    have hxpos : 0<l x0 := by
      refine lt_of_le_of_ne (h0 x0 hx0.1) ?_
      intro h
      exact (not_lt_of_ge hx0.2) (hplus x0 hx0.1 h.symm)
    let C := 1-d x1
    have hC : 0<C := by have h1 : d x1 ≤ 0 := hx1.2; dsimp [C]; linarith
    refine ⟨l x0/C, div_pos hxpos hC, ?_⟩
    intro η hη hη' x hx
    by_cases hdx : d x≤0
    · have hxb : x∈B := ⟨hx,hdx⟩
      have hΔ : η*C<l x0 := (lt_div_iff₀ hC).mp hη'
      have hA : l x0≤l x := hmin hxb
      have hD : d x1≤d x := hdmin hxb
      have hDD : η*(-C)≤η*d x := mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) hη.le
      linarith
    · exact add_nonneg (h0 x hx) (mul_nonneg hη.le (le_of_lt (lt_of_not_ge hdx)))
  · refine ⟨1,zero_lt_one,?_⟩
    intro η hη _ x hx
    have hdx : 0<d x := by
      by_contra! hh
      exact hB ⟨x,hx,hh⟩
    exact add_nonneg (h0 x hx) (mul_nonneg hη.le hdx.le)

#print axioms compact_support_strict
end CDBipartite
