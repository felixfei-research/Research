import BoundaryCotangent
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
namespace TruncatedCircumradius
open Set Filter
open scoped Topology
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
theorem concave_open_supergradient {Ω : Set V} (ho : IsOpen Ω) {u : V → ℝ}
    (hu : ConcaveOn ℝ Ω u) {x : V} (hx : x ∈ Ω) :
    ∃ g : StrongDual ℝ V, ∀ y ∈ Ω, u y ≤ u x + g (y-x) := by
  have hc := hu.continuousOn ho
  let S : Set (V × ℝ) := {p | p.1 ∈ Ω ∧ p.2 < u p.1}
  have hS : Convex ℝ S := by
    intro a ha b hb p q hp hq hs
    change a.1 ∈ Ω ∧ a.2 < u a.1 at ha
    change b.1 ∈ Ω ∧ b.2 < u b.1 at hb
    have hA := hu.1 ha.1 hb.1 hp hq hs
    have hB := hu.2 ha.1 hb.1 hp hq hs
    refine ⟨hA,?_⟩
    change p*a.2+q*b.2 < _
    change p*u a.1+q*u b.1 ≤ _ at hB
    apply lt_of_lt_of_le _ hB
    rcases (le_iff_lt_or_eq.mp hp) with hm|hm
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha.2 hm) (mul_le_mul_of_nonneg_left hb.2.le hq)
    · have hq' : 0 < q := by linarith
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha.2.le hp) (mul_lt_mul_of_pos_left hb.2 hq')
  have hO : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hx' : p.1 ∈ Ω := hp.1
    have hc' : ContinuousAt u p.1 := (hc p.1 hx').continuousAt (ho.mem_nhds hx')
    have H := (continuousAt_snd.eventually_lt (hc'.comp continuousAt_fst)) hp.2
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (ho.mem_nhds hx'),H] with q h1 h2
    exact ⟨h1,h2⟩
  obtain ⟨F,hF⟩ := geometric_hahn_banach_open_point hS hO
    (show (x,u x) ∉ S from fun h => lt_irrefl _ h.2)
  let A : V →L[ℝ] ℝ := F.comp (ContinuousLinearMap.inl ℝ V ℝ)
  let b := F (0,1)
  have hsplit (z : V) (r : ℝ) : F (z,r) = A z + r*b := by
    rw [show (z,r)=(z,0)+r • ((0,1):V×ℝ) by simp, map_add,map_smul,smul_eq_mul]
    rfl
  have hb : 0 < b := by
    have H := hF (x,u x-1) ⟨hx,by linarith⟩
    rw [hsplit,hsplit] at H
    linarith
  refine ⟨(-b⁻¹) • A,?_⟩
  intro y hy
  have H : F (y,u y) ≤ F (x,u x) := by
    have ht : Tendsto (fun r : ℝ => F (y,r)) (𝓝[<] (u y)) (𝓝 (F (y,u y))) :=
      (F.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.continuousWithinAt
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hF (y,r) ⟨hy,hr⟩).le
  rw [hsplit,hsplit] at H
  change u y ≤ u x + -b⁻¹ * A (y-x)
  rw [map_sub]
  have Hb : b*b⁻¹=1 := mul_inv_cancel₀ hb.ne'
  apply (le_of_mul_le_mul_left _ hb)
  nlinarith only [H,congrArg (fun q => q*(A y-A x)) Hb]
end
end TruncatedCircumradius
