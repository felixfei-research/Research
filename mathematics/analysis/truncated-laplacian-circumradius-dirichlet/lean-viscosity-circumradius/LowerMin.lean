import Mathlib.Topology.Semicontinuous
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
namespace TruncatedCircumradius
open Set
theorem lsc_attains_min_of_bounded_below {E : Type*} [TopologicalSpace E]
    {K : Set E} {f : E → ℝ} {l : ℝ} (hK : IsCompact K)
    (hClosed : IsClosed K) (hne : K.Nonempty)
    (hlsc : LowerSemicontinuousOn f K) (hlo : ∀ x ∈ K, l ≤ f x) :
    ∃ x ∈ K, ∀ y ∈ K, f x ≤ f y := by
  obtain ⟨z,hz⟩ := hne
  let S : Set (E × ℝ) := (K ×ˢ Icc l (f z)) ∩ {p | p.1 ∈ K ∧ f p.1 ≤ p.2}
  have hS : IsCompact S :=
    (hK.prod isCompact_Icc).inter_right
      ((lowerSemicontinuousOn_iff_isClosed_epigraph hClosed).1 hlsc)
  have hneS : S.Nonempty := ⟨(z,f z), ⟨hz,hlo z hz,le_rfl⟩, hz, le_rfl⟩
  obtain ⟨p,hp,hmin⟩ := hS.exists_isMinOn hneS continuous_snd.continuousOn
  refine ⟨p.1,hp.1.1,?_⟩
  intro y hy
  by_cases h : f y ≤ f z
  · exact hp.2.2.trans (hmin (show (y,f y) ∈ S from ⟨⟨hy,hlo y hy,h⟩,hy,le_rfl⟩))
  · exact hp.2.2.trans (hp.1.2.2.trans (le_of_lt (lt_of_not_ge h)))
end TruncatedCircumradius
