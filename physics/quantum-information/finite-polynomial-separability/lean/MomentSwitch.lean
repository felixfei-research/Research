import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Ring
import SevenVertexGram
import SupportingQuartic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

namespace ChenDokovic
open Filter
open scoped Topology BigOperators

/-- The cone compactness step of the paper: all normalized nonnegative tests
pass after any fixed positive interior mixing, then sufficiently small η. -/
theorem passes_compact_tests_after_mixing {Y : Type*} [TopologicalSpace Y]
    {K : Set Y} (hk : IsCompact K) (L J D : Y → ℝ)
    (hLc : Continuous L) (hJc : Continuous J) (hDc : Continuous D)
    (hL : ∀ y ∈ K, 0 ≤ L y)
    (hJ : ∀ y ∈ K, 0 < J y)
    (hD : ∀ y ∈ K, L y = 0 → 0 ≤ D y)
    (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℝ in 𝓝 0, 0 < n →
      ∀ y ∈ K, 0 ≤ L y + n * (D y + e * (J y - L y)) := by
  let B := fun y => D y + e * (J y - L y)
  have hcB : Continuous B := hDc.add (continuous_const.mul (hJc.sub hLc))
  have hc : Continuous (fun p : ℝ × Y => L p.2 + p.1 * B p.2) :=
    (hLc.comp continuous_snd).add (continuous_fst.mul (hcB.comp continuous_snd))
  have hlocal : ∀ y ∈ K, ∀ᶠ p : ℝ × Y in 𝓝 ((0 : ℝ),y),
      0 < p.1 → p.2 ∈ K → 0 ≤ L p.2 + p.1 * B p.2 := by
    intro y hy
    rcases (hL y hy).eq_or_lt with hz|hp
    · have hb : 0 < B y := by
        dsimp [B]
        rw [← hz,sub_zero]
        exact add_pos_of_nonneg_of_pos (hD y hy hz.symm) (mul_pos he (hJ y hy))
      have hh : ∀ᶠ p : ℝ × Y in 𝓝 ((0 : ℝ),y), 0 < B p.2 :=
        continuousAt_const.eventually_lt
          ((hcB.comp continuous_snd).continuousAt (x := (0,y))) hb
      filter_upwards [hh] with p h hp hk'
      exact add_nonneg (hL p.2 hk') (mul_pos hp h).le
    · have hh : ∀ᶠ p : ℝ × Y in 𝓝 ((0 : ℝ),y), 0 < L p.2 + p.1 * B p.2 :=
        continuousAt_const.eventually_lt (hc.continuousAt (x := (0,y))) (by simpa using hp)
      filter_upwards [hh] with p h _ _
      exact h.le
  have h := hk.eventually_forall_of_forall_eventually
    (P := fun (n : ℝ) y => 0 < n → y ∈ K → 0 ≤ L y + n * B y) hlocal
  filter_upwards [h] with n hn hp y hy
  exact hn y hy hp hy

/-- The complementary explicit test rejects every positive η once epsilon has
been fixed strictly below the correct signed threshold. -/
theorem rejects_on_supporting_test (s j e n : ℝ) (_hs : s < 0) (hj : 0 < j)
    (_he : 0 < e) (hsmall : e < -s/j) (hn : 0 < n) :
    n*(s + e*j) < 0 := by
  have h := (lt_div_iff₀ hj).mp hsmall
  exact mul_neg_of_pos_of_neg hn (by linarith)

/-- Formula (6) vanishes at each of the seven exact atoms. -/
theorem supportingQuartic_at_atom (t : ℝ) (i : Fin 7) :
    supportingQuartic t (cubeVertex i).1 (cubeVertex i).2.1 (cubeVertex i).2.2 = 0 := by
  fin_cases i <;> norm_num [cubeVertex,supportingQuartic,H,q]

theorem supportingQuartic_average_zero (t : ℝ) :
    (∑ i : Fin 7,
      supportingQuartic t (cubeVertex i).1 (cubeVertex i).2.1 (cubeVertex i).2.2) / 7 = 0 := by
  simp [supportingQuartic_at_atom]

/-- D acts on the four exposed coefficients exactly as the paper's equation (4).
The witness has coefficients (t², 1-2t, 1, 1). -/
theorem exposed_witness_direction (t s : ℝ) :
    t^2 * 1 + (1-2*t)*t + 1*t^2 + 1*(-t+s) = s := by ring

/-- The two touched signed square-root chart limits yield precisely these
two inequalities. This proves the arithmetic implication (5), not the
chart-limit construction that supplies its premises. -/
theorem exposed_nonneg_direction (a b c d t s : ℝ) (hd : 0 ≤ d)
    (hl : 0 ≤ a+b*t+c*t^2+d*(-t))
    (hr : 0 ≤ a+b*t+c*t^2+d*(t*(1+t)))
    (hs : 0 ≤ s ∨ (-1 < t ∧ t < 0 ∧ t*(1+t) ≤ -t+s)) :
    0 ≤ a+b*t+c*t^2+d*(-t+s) := by
  rcases hs with hs|hs
  · have h := mul_nonneg hd hs
    nlinarith
  · have h := mul_le_mul_of_nonneg_left hs.2.2 hd
    linarith

#print axioms passes_compact_tests_after_mixing
#print axioms rejects_on_supporting_test
#print axioms supportingQuartic_average_zero
#print axioms exposed_witness_direction
#print axioms exposed_nonneg_direction
end ChenDokovic

namespace ChenDokovic

abbrev ExposedMoments := Fin 4 → ℝ

/-- Four moments from the actual unit-rescaled Bloch sphere of radius √3. -/
def exposedAtom (v : Vertex) : ExposedMoments :=
  ![(q v.1)^2, q v.1 * q v.2.1, (q v.2.1)^2, H v.1 v.2.1 v.2.2]

def exposedSphere : Set Vertex :=
  {v | v.1^2+v.2.1^2+v.2.2^2=3}

def exposedHull : Set ExposedMoments := convexHull ℝ (exposedAtom '' exposedSphere)

def exposedDirection (t s : ℝ) : ExposedMoments := ![1,t,t^2,-t+s]

def supportEvaluation (t : ℝ) (m : ExposedMoments) : ℝ :=
  t^2*m 0 + (1-2*t)*m 1 + m 2 + m 3

theorem supports_exposedHull (t : ℝ) (ht : 1 ≤ t) :
    ∀ m ∈ exposedHull, 0 ≤ supportEvaluation t m := by
  have hlin : IsLinearMap ℝ (supportEvaluation t) := by
    constructor
    · intro a b
      simp only [supportEvaluation,Pi.add_apply]
      ring
    · intro c a
      simp only [supportEvaluation,Pi.smul_apply,smul_eq_mul]
      ring
  have hconv := convex_halfSpace_ge hlin (0 : ℝ)
  apply convexHull_min _ hconv
  rintro m ⟨v,hv,rfl⟩
  change 0 ≤ supportEvaluation t (exposedAtom v)
  have he : supportEvaluation t (exposedAtom v) =
      supportingQuartic t v.1 v.2.1 v.2.2 := by
    simp [supportEvaluation,exposedAtom,supportingQuartic]
    ring
  rw [he]
  exact supportingQuartic_nonneg t v.1 v.2.1 v.2.2 ht hv

/-- Actual convex-hull exclusion, not merely negativity of a formal
tangent: any full moment vector with this projection cannot be in the
convex hull of sphere evaluations. -/
theorem negative_side_outside_projected_moments
    (t s e n : ℝ) (J : ExposedMoments) (ht : 1 ≤ t)
    (hj : 0 < supportEvaluation t J) (he : e < -s/(supportEvaluation t J))
    (hn : 0 < n) :
    n • (exposedDirection t s + e • J) ∉ exposedHull := by
  intro h
  have hnon := supports_exposedHull t ht _ h
  have hneg : n*(s+e*supportEvaluation t J) < 0 := by
    have hsmall := (lt_div_iff₀ hj).mp he
    exact mul_neg_of_pos_of_neg hn (by linarith)
  have heval : supportEvaluation t (n • (exposedDirection t s + e • J)) =
      n*(s+e*supportEvaluation t J) := by
    simp only [supportEvaluation,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    simp [exposedDirection]
    ring
  exact not_lt_of_ge hnon (heval.symm ▸ hneg)

#print axioms supports_exposedHull
#print axioms negative_side_outside_projected_moments
end ChenDokovic
