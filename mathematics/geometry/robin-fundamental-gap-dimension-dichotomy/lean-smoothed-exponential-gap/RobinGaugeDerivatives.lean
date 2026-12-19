import RobinSmoothGauges
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv

open Set Filter Topology
open scoped Pointwise

noncomputable section
namespace RobinSmoothing
open RobinThin

theorem convex_directional_derivative_limit (f : ℕ→ℝ→ℝ) (f₀ : ℝ→ℝ)
    (d : ℕ→ℝ) (d₀ : ℝ)
    (conv : ∀ n, ConvexOn ℝ univ (f n))
    (hd : ∀ n, HasDerivAt (f n) (d n) 0) (hd₀ : HasDerivAt f₀ d₀ 0)
    (hpoint : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) :
    Tendsto d atTop (𝓝 d₀) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hnear : ∀ᶠ x in 𝓝[≠] (0:ℝ), dist (slope f₀ 0 x) d₀ < ε/3 :=
    (hasDerivAt_iff_tendsto_slope.mp hd₀).eventually (Metric.ball_mem_nhds d₀ (by positivity))
  have hnR := hnear.filter_mono
    (nhdsWithin_mono 0 (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ hx => ne_of_gt hx))
  have hnL := hnear.filter_mono
    (nhdsWithin_mono 0 (show Iio (0:ℝ) ⊆ {0}ᶜ from fun _ hx => ne_of_lt hx))
  obtain ⟨R,hR,hR0⟩ := (hnR.and (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0:ℝ), x∈Ioi 0)).exists
  obtain ⟨L,hL,hL0⟩ := (hnL.and (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[<] (0:ℝ), x∈Iio 0)).exists
  have hsl (x : ℝ) : Tendsto (fun n => slope (f n) 0 x) atTop (𝓝 (slope f₀ 0 x)) := by
    simpa [slope_def_field] using ((hpoint x).sub (hpoint 0)).div_const (x-0)
  have hnearR := (hsl R).eventually (Metric.ball_mem_nhds (slope f₀ 0 R) (by positivity : 0<ε/3))
  have hnearL := (hsl L).eventually (Metric.ball_mem_nhds (slope f₀ 0 L) (by positivity : 0<ε/3))
  apply eventually_atTop.mp
  filter_upwards [hnearR,hnearL] with n hnR' hnL'
  have hU := (conv n).le_slope_of_hasDerivAt (mem_univ 0) (mem_univ R) hR0 (hd n)
  have hD := (conv n).slope_le_of_hasDerivAt (mem_univ L) (mem_univ 0) hL0 (hd n)
  rw [slope_comm] at hD
  change dist (slope (f n) 0 R) (slope f₀ 0 R)<ε/3 at hnR'
  change dist (slope (f n) 0 L) (slope f₀ 0 L)<ε/3 at hnL'
  rw [Real.dist_eq,abs_lt] at hnR' hnL' hR hL ⊢
  constructor <;> linarith

theorem convex_along_gauge {k : ℕ} {S : Set (ThinPoint k)}
    (hc : Convex ℝ S) (ha : Absorbent ℝ S) (x v : ThinPoint k) :
    ConvexOn ℝ univ (fun t : ℝ => gauge S (x+t • v)) := by
  refine ⟨convex_univ,?_⟩
  intro a _ b _ s t hs ht hst
  change gauge S (x+(s*a+t*b)•v) ≤ s*gauge S (x+a•v)+t*gauge S (x+b•v)
  have he : x+(s*a+t*b)•v = s • (x+a•v)+t • (x+b•v) := by
    rw [smul_add,smul_add,smul_smul,smul_smul,add_smul]
    have hx : s • x+t • x = x := by rw [← add_smul,hst,one_smul]
    nth_rw 1 [←hx]
    abel
  rw [he]
  exact (gauge_add_le hc ha _ _).trans_eq (by
    rw [gauge_smul_of_nonneg hs,gauge_smul_of_nonneg ht]
    rfl)

theorem actual_radial_gauge_directional_derivatives_converge
    (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (x v : ThinPoint k)
    (d : ℕ→ℝ) (d₀ : ℝ)
    (hd : ∀ n, HasDerivAt (fun t : ℝ => gauge (approximant k D ε n) (x+t•v)) (d n) 0)
    (hd₀ : HasDerivAt (fun t : ℝ => gauge (thinCutCube k D ε) (x+t•v)) d₀ 0) :
    Tendsto d atTop (𝓝 d₀) := by
  refine convex_directional_derivative_limit
    (fun n t => gauge (approximant k D ε n) (x+t•v))
    (fun t => gauge (thinCutCube k D ε) (x+t•v)) d d₀ ?_ hd hd₀ ?_
  · intro n
    have hc : Convex ℝ (approximant k D ε n) := by
      change Convex ℝ {x | expWalls (thinWallFamily k D ε) (steepness k D ε n) x<1}
      simpa only [mem_univ,true_and] using (expWalls_strictConvex
        (thinWallFamily k D ε) (steepness_bounds k hD hε n).1).convexOn.convex_lt 1
    have ha : Absorbent ℝ (approximant k D ε n) :=
      absorbent_nhds_zero ((expBody_open _ _).mem_nhds (approximant_at_origin k hD hε n))
    exact convex_along_gauge hc ha x v
  · intro t
    exact actual_radial_gauges_converge k hD hε (x+t•v)

#print axioms actual_radial_gauge_directional_derivatives_converge

end RobinSmoothing
