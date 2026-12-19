import RobinCapsuleEllipsoids
import RobinGaugeDerivatives
import RobinChartCoefficients

open Set Filter Topology Metric MeasureTheory
open scoped Pointwise

noncomputable section
namespace RobinCapsule

theorem capsule_gauge_convex_along {d : ℕ} {Ω : Set (Ambient d)}
    (hco : Convex ℝ Ω) (ha : Absorbent ℝ Ω) (x v : Ambient d) :
    ConvexOn ℝ univ (fun t : ℝ => gauge Ω (x+t•v)) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ s t hs ht hst
  change gauge Ω (x+(s*a+t*b)•v) ≤ s*gauge Ω (x+a•v)+t*gauge Ω (x+b•v)
  have h : s • (x+a•v)+t • (x+b•v)=x+(s*a+t*b)•v := by
    simp only [smul_add,smul_smul,add_smul]
    have hx : s • x+t • x=x := by rw [←add_smul,hst,one_smul]
    calc
      _ = (s • x+t • x)+((s*a)•v+(t*b)•v) := by abel
      _ = _ := by rw [hx]
  rw [←h]
  exact (gauge_add_le hco ha _ _).trans_eq (by
    rw [gauge_smul_of_nonneg hs,gauge_smul_of_nonneg ht]
    rfl)

theorem capsule_round_gauge_dir_tendsto {d : ℕ} {s ε : ℝ} (hs : 0<s) (hε : 0<ε)
    (δ : ℕ→ℝ) (hδ : ∀ n, 0<δ n) (hds : ∀ n, δ n ≤ s)
    (hlim : Tendsto δ atTop (𝓝 0)) (x v : Ambient d) (G : ℕ→ℝ) (G₀ : ℝ)
    (hD : ∀ n, HasDerivAt (fun t : ℝ => gauge (roundedCapsule d s ε (δ n)) (x+t•v)) (G n) 0)
    (hD₀ : HasDerivAt (fun t : ℝ => gauge (actualCapsule d (2*(s+ε)) ε) (x+t•v)) G₀ 0) :
    Tendsto G atTop (𝓝 G₀) := by
  refine RobinSmoothing.convex_directional_derivative_limit _ _ G G₀ ?_ hD hD₀ ?_
  · intro n
    have hB : Absorbent ℝ (actualCapsule d (2*(s+ε)) ε) :=
      (absorbent_nhds_zero (Metric.ball_mem_nhds 0 hε)).mono (capsule_contains_center_ball d hs)
    apply capsule_gauge_convex_along _ (hB.mono (rounded_capsule_sandwich d hs hε (hδ n)).1) x v
    exact (ellipsoid_strictly_convex hs (hδ n)).convex.add (convex_ball _ _)
  · intro t
    exact rounded_capsule_gauge_tendsto hs hε δ hδ hlim (x+t•v)

abbrev RadialGaugeJet (d : ℕ) := ℝ × (Fin (d+2)→ℝ)

theorem radial_gauge_jet_tendsto {d : ℕ} {s ε : ℝ} (hs : 0<s) (hε : 0<ε)
    (δ : ℕ→ℝ) (hδ : ∀ n, 0<δ n) (hds : ∀ n, δ n≤s)
    (hlim : Tendsto δ atTop (𝓝 0)) (x : Ambient d)
    (p : ℕ→Fin (d+2)→ℝ) (p₀ : Fin (d+2)→ℝ)
    (hp : ∀ n i, HasDerivAt (fun t : ℝ =>
      gauge (roundedCapsule d s ε (δ n)) (x+t•EuclideanSpace.single i 1)) (p n i) 0)
    (hp₀ : ∀ i, HasDerivAt (fun t : ℝ =>
      gauge (actualCapsule d (2*(s+ε)) ε) (x+t•EuclideanSpace.single i 1)) (p₀ i) 0) :
    Tendsto (fun n => (gauge (roundedCapsule d s ε (δ n)) x,p n) : ℕ→RadialGaugeJet d)
      atTop (𝓝 (gauge (actualCapsule d (2*(s+ε)) ε) x,p₀)) := by
  apply (rounded_capsule_gauge_tendsto hs hε δ hδ hlim x).prodMk_nhds
  apply tendsto_pi_nhds.mpr
  intro i
  exact capsule_round_gauge_dir_tendsto hs hε δ hδ hds hlim x (EuclideanSpace.single i 1)
    (fun n => p n i) (p₀ i) (fun n => hp n i) (hp₀ i)

#print axioms radial_gauge_jet_tendsto
end RobinCapsule
