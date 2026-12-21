import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Iwaniec–Martin Hodge reflection, Section 2: the
symmetric-mollifier contact argument. Translation, weak exterior calculus,
and the concrete cutoff construction are interfaces, not assumed contact.
In particular the deficit is derived, not a stated premise. -/
namespace HodgeContact
open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {G H : Type*} [MeasurableSpace G] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma even_average_identity
    (ν : Measure G) [IsProbabilityMeasure ν]
    (inv : G ≃ᵐ G) (even : MeasurePreserving inv ν ν)
    (T : G → H ≃ₗᵢ[ℝ] H) (hinv : ∀ u, T (inv u) = (T u).symm)
    (h z : H) (hz : Integrable (fun u => T u z) ν) :
    let f := fun u => ⟪T u h-h,T u z-z⟫_ℝ
    Integrable f ν ∧
      ⟪h,(∫ u, T u z ∂ν)-z⟫_ℝ = -(1/2:ℝ)*(∫ u, f u ∂ν) := by
  let v := fun u => ⟪h,T u z⟫_ℝ-⟪h,z⟫_ℝ
  let e := fun u => ⟪T u h-h,T u z-z⟫_ℝ
  have hv : Integrable v ν := (hz.const_inner h).sub (integrable_const _)
  have hvi : Integrable (fun u => v (inv u)) ν := even.integrable_comp_of_integrable hv
  have hcalc : ∀ u, e u = -(v u+v (inv u)) := by
    intro u
    have hh : ⟪T u h,z⟫_ℝ = ⟪h,T (inv u) z⟫_ℝ := by
      rw [(T u).inner_map_eq_flip,hinv]
    simp only [e,v,inner_sub_left,inner_sub_right,LinearIsometryEquiv.inner_map_map,hh]
    ring
  have he : Integrable e ν := (hv.add hvi).neg.congr (Eventually.of_forall fun u => (hcalc u).symm)
  refine ⟨he,?_⟩
  change ⟪h,(∫ u, T u z ∂ν)-z⟫_ℝ = -(1/2:ℝ)*(∫ u, e u ∂ν)
  have h1 : ⟪h,(∫ u, T u z ∂ν)-z⟫_ℝ = ∫ u, v u ∂ν := by
    simp only [inner_sub_right, v]
    rw [integral_sub (hz.const_inner h) (integrable_const _), integral_inner hz,
      integral_const]
    simp
  have h2 : (∫ u, e u ∂ν) = -(2 * ∫ u, v u ∂ν) := by
    rw [integral_congr_ae (Eventually.of_forall hcalc),integral_neg,integral_add hv hvi,
      even.integral_comp' v]
    ring
  rw [h1,h2]
  ring

/-- Evenness and the two H¹ translation estimates give a quadratic,
rather than merely linear, variational deficit. This is (2.4). -/
theorem even_average_deficit
    (ν : Measure G) [IsProbabilityMeasure ν]
    (inv : G ≃ᵐ G) (even : MeasurePreserving inv ν ν)
    (T : G → H ≃ₗᵢ[ℝ] H) (hinv : ∀ u, T (inv u) = (T u).symm)
    (h z : H) (hz : Integrable (fun u => T u z) ν)
    (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hH : ∀ᵐ u ∂ν, ‖T u h-h‖ ≤ a*t)
    (hZ : ∀ᵐ u ∂ν, ‖T u z-z‖ ≤ b*t) :
    |⟪h,(∫ u, T u z ∂ν)-z⟫_ℝ| ≤ a*b*t^2/2 := by
  obtain ⟨he,hi⟩ := even_average_identity ν inv even T hinv h z hz
  let e := fun u => ⟪T u h-h,T u z-z⟫_ℝ
  have hbnd : ∀ᵐ u ∂ν, |e u| ≤ (a*t)*(b*t) := by
    filter_upwards [hH,hZ] with u hu hzu
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hu hzu (norm_nonneg _) (mul_nonneg ha ht))
  have hs : |∫ u, e u ∂ν| ≤ (a*t)*(b*t) := calc
    _ ≤ ∫ u, |e u| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ _ : G, (a*t)*(b*t) ∂ν := integral_mono_ae he.abs (integrable_const _) hbnd
    _ = _ := by simp [integral_const]
  rw [hi,abs_mul,show |-(1/2:ℝ)|=1/2 by norm_num]
  nlinarith only [hs]

/-- The additional cutoff derivative belongs to the R-ball with both
signs: outside the slack region it is zero, on slack the epsilon
margin pays for its full norm. This is the pointwise admissibility
used with the derivative-preserving coclosed projection. -/
theorem two_sign_cap {W : Type*} [NormedAddCommGroup W]
    (R eps : ℝ) (u q : W) (hu : ‖u‖ ≤ R) (hq : ‖q‖ ≤ eps)
    (hslack : q ≠ 0 → ‖u‖ ≤ R-eps) :
    ‖u+q‖ ≤ R ∧ ‖u-q‖ ≤ R := by
  by_cases h : q=0
  · simpa [h] using And.intro hu hu
  · have hh : ‖u‖+‖q‖ ≤ R := by linarith only [hslack h,hq]
    exact ⟨(norm_add_le _ _).trans hh, (norm_sub_le _ _).trans hh⟩

/-- Sections 2.4–2.5 in the precise Hilbert variation setup: an even
mollifier improves the projection error to order t² without making the
test small in its own norm. The admissible two-signed perturbations are
only order t. Therefore every limiting unprojected slack test
has zero pairing with the residual. No vanishing test/deficit is assumed. -/
theorem contact_from_even_projected_tests
    (C : Set H) (hC : Convex ℝ C) (eta z : H) (hmem : z ∈ C)
    (hproj : ‖eta-z‖ = ⨅ x : C, ‖eta-(x:H)‖)
    (P : H →ₗ[ℝ] H) (hPsymm : ∀ a b, ⟪P a,b⟫_ℝ = ⟪a,P b⟫_ℝ)
    (hPfix : P (eta-z)=eta-z)
    (ν : ℕ → Measure G) [∀ n, IsProbabilityMeasure (ν n)]
    (inv : G ≃ᵐ G) (even : ∀ n, MeasurePreserving inv (ν n) (ν n))
    (T : G → H ≃ₗᵢ[ℝ] H) (hinv : ∀ u, T (inv u)=(T u).symm)
    (scale : ℕ → ℝ) (ht : ∀ n, 0 < scale n) (ht0 : Tendsto scale atTop (𝓝 0))
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hzint : ∀ n, Integrable (fun u => T u z) (ν n))
    (hH : ∀ n, ∀ᵐ u ∂(ν n), ‖T u (eta-z)-(eta-z)‖ ≤ a*scale n)
    (hZ : ∀ n, ∀ᵐ u ∂(ν n), ‖T u z-z‖ ≤ b*scale n)
    (q : ℕ → H) (q0 : H)
    (hq : Tendsto (fun n => ⟪eta-z, q n⟫_ℝ) atTop (𝓝 ⟪eta-z,q0⟫_ℝ))
    (hplus : ∀ n, (∫ u, T u z ∂(ν n)) + (c*scale n) • P (q n) ∈ C)
    (hminus : ∀ n, (∫ u, T u z ∂(ν n)) - (c*scale n) • P (q n) ∈ C) :
    ⟪eta-z,q0⟫_ℝ=0 := by
  have hp := (norm_eq_iInf_iff_real_inner_le_zero hC hmem).1 hproj
  let hs := eta-z
  have hqeq : ∀ n, ⟪hs,P (q n)⟫_ℝ=⟪hs,q n⟫_ℝ := by
    intro n
    rw [← hPsymm,hPfix]
  have hbd : ∀ n, |⟪hs,q n⟫_ℝ| ≤ (a*b/(2*c))*scale n := by
    intro n
    let t := scale n
    have ht' : 0 < t := ht n
    let zt := ∫ u, T u z ∂(ν n)
    have hplus' := hp (zt+(c*t) • P (q n)) (hplus n)
    have hminus' := hp (zt-(c*t) • P (q n)) (hminus n)
    have he1 : zt+(c*t) • P (q n)-z=(zt-z)+(c*t) • P (q n) := by abel
    have he2 : zt-(c*t) • P (q n)-z=(zt-z)-(c*t) • P (q n) := by abel
    change ⟪hs,zt+(c*t) • P (q n)-z⟫_ℝ ≤ 0 at hplus'
    change ⟪hs,zt-(c*t) • P (q n)-z⟫_ℝ ≤ 0 at hminus'
    rw [he1,inner_add_right,real_inner_smul_right,hqeq] at hplus'
    rw [he2,inner_sub_right,real_inner_smul_right,hqeq] at hminus'
    have hd := even_average_deficit (ν n) inv (even n) T hinv hs z (hzint n)
      a b t ha hb ht'.le (hH n) (hZ n)
    change |⟪hs,zt-z⟫_ℝ| ≤ a*b*t^2/2 at hd
    have hAbs : |(c*t)*⟪hs,q n⟫_ℝ| ≤ -⟪hs,zt-z⟫_ℝ :=
      abs_le.mpr ⟨by linarith only [hminus'], by linarith only [hplus']⟩
    have hx := hAbs.trans ((neg_le_abs _).trans hd)
    rw [abs_mul,abs_of_pos (mul_pos hc ht')] at hx
    apply le_of_mul_le_mul_right _ (mul_pos hc ht')
    calc
      _ ≤ a*b*t^2/2 := by simpa only [mul_comm] using hx
      _ = _ := by field_simp <;> ring
  have hsmall : Tendsto (fun n => (a*b/(2*c))*scale n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht0.const_mul (a*b/(2*c))
  have hh : |⟪eta-z,q0⟫_ℝ| ≤ 0 :=
    le_of_tendsto_of_tendsto hq.abs hsmall (Eventually.of_forall hbd)
  exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))

#print axioms HodgeContact.two_sign_cap
#print axioms HodgeContact.even_average_deficit
#print axioms HodgeContact.contact_from_even_projected_tests
end HodgeContact
