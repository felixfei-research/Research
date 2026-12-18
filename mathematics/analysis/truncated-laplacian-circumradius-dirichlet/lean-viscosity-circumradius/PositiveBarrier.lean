import LowerMin
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic
namespace TruncatedCircumradius
open Set Filter
open scoped Topology
theorem lsc_div_positive {E : Type*} [TopologicalSpace E] {K : Set E} {u w : E → ℝ}
    (hu : LowerSemicontinuousOn u K) (hw : ContinuousOn w K)
    (hp : ∀ x ∈ K, 0 < w x) : LowerSemicontinuousOn (fun x => u x / w x) K := by
  intro x hx y hy
  have hx' := hp x hx
  obtain ⟨b, hb, hbu⟩ := exists_between ((lt_div_iff₀ hx').1 hy)
  have ev : ∀ᶠ z in 𝓝[K] x, y * w z < b :=
    hw x hx ((isOpen_lt (continuous_const.mul continuous_id) continuous_const).mem_nhds hb)
  filter_upwards [hu x hx b hbu, ev, self_mem_nhdsWithin] with z hz hzb hzK
  exact (lt_div_iff₀ (hp z hzK)).2 (hzb.trans hz)
def ScalarLowerTest (a b μ : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ x ∈ Ioo a b, ∀ g : ℝ → ℝ,
    g x = u x → (∀ᶠ y in 𝓝 x, g y ≤ u y) →
    Differentiable ℝ g → Differentiable ℝ (deriv g) →
    deriv (deriv g) x + μ * u x ≤ 0

theorem positive_strict_barrier {a b μ : ℝ} (hab : a < b) {u w : ℝ → ℝ}
    (hu : LowerSemicontinuousOn u (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < u t)
    (hw : Differentiable ℝ w) (hw' : Differentiable ℝ (deriv w))
    (hwp : ∀ t ∈ Icc a b, 0 < w t) (ha : w a ≤ u a) (hb : w b ≤ u b)
    (hstrict : ∀ t ∈ Ioo a b, 0 < deriv (deriv w) t + μ * w t)
    (hvis : ScalarLowerTest a b μ u) :
    ∀ t ∈ Icc a b, w t ≤ u t := by
  intro t ht
  by_contra! hf
  obtain ⟨x,hx,hxmin⟩ := lsc_attains_min_of_bounded_below isCompact_Icc isClosed_Icc
    (nonempty_Icc.mpr hab.le) (lsc_div_positive hu hw.continuous.continuousOn hwp)
    (l := 0) (fun s hs => (div_pos (hpos s hs) (hwp s hs)).le)
  let c := u x / w x
  have hc : 0 < c := div_pos (hpos _ hx) (hwp _ hx)
  have hct : c < 1 := (hxmin _ ht).trans_lt ((div_lt_one (hwp _ ht)).2 hf)
  have hxab : x ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩
    · intro e
      subst x
      exact (not_le_of_gt hct) ((one_le_div (hwp _ hx)).2 ha)
    · intro e
      subst x
      exact (not_le_of_gt hct) ((one_le_div (hwp _ hx)).2 hb)
  have heq : c * w x = u x := div_mul_cancel₀ _ (hwp _ hx).ne'
  have hevent : ∀ᶠ y in 𝓝 x, c * w y ≤ u y := by
    filter_upwards [Icc_mem_nhds hxab.1 hxab.2] with y hy
    exact (le_div_iff₀ (hwp _ hy)).1 (hxmin _ hy)
  have hd : deriv (fun t => c * w t) = fun t => c * deriv w t := by
    funext t
    exact ((hw t).hasDerivAt.const_mul c).deriv
  have hd₁ : Differentiable ℝ (fun t => c*w t) :=
    fun t => ((hw t).hasDerivAt.const_mul c).differentiableAt
  have hd₂ : Differentiable ℝ (deriv (fun t => c*w t)) := by
    rw [hd]
    exact fun t => ((hw' t).hasDerivAt.const_mul c).differentiableAt
  have hh := hvis x hxab (fun t => c*w t) heq hevent hd₁ hd₂
  rw [hd, ((hw' x).hasDerivAt.const_mul c).deriv, ← heq] at hh
  nlinarith [mul_pos hc (hstrict x hxab)]
end TruncatedCircumradius
