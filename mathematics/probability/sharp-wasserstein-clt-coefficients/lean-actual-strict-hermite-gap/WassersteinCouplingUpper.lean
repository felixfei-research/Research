import WassersteinVectorLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1300000

abbrev Plane := ℝ×ℝ
abbrev jointSumLaw (n : ℕ) : Measure Plane := (normalizedSumLaw n).prod (normalizedSumLaw n)

def physicalDistance (a b : Plane) : ℝ :=
  Real.sqrt ((a.1-b.1)^2 + (a.2-b.2)^2)

def Coupling (μ ν : Measure Plane) :=
  {π : Measure (Plane × Plane) //
    π.map Prod.fst = μ ∧ π.map Prod.snd = ν}

def actualWasserstein (p : ℝ≥0∞) (μ ν : Measure Plane) : ℝ≥0∞ :=
  ⨅ π : Coupling μ ν, eLpNorm (fun z => physicalDistance z.1 z.2) p π.val

theorem graph_coupling_upper (p : ℝ≥0∞) (μ ν : Measure Plane)
    (T : Plane → Plane) (hT : Measurable T) (hLaw : μ.map T = ν) :
    actualWasserstein p μ ν ≤ eLpNorm (fun z => physicalDistance z (T z)) p μ := by
  let Φ : Plane → Plane×Plane := fun z => (z,T z)
  have hΦ : Measurable Φ := measurable_id.prodMk hT
  let π : Coupling μ ν := ⟨μ.map Φ, by
    rw [Measure.map_map measurable_fst hΦ]
    exact Measure.map_id, by
    rw [Measure.map_map measurable_snd hΦ]
    exact hLaw⟩
  apply (iInf_le _ π).trans_eq
  have hd : Measurable (fun z : Plane×Plane => physicalDistance z.1 z.2) := by
    apply Continuous.measurable
    unfold physicalDistance
    fun_prop
  exact (eLpNorm_map_measure hd.aestronglyMeasurable hΦ.aemeasurable)

def pairQuantile (n : ℕ) (z : Plane) : Plane :=
  (normalizedQuantile n z.1,normalizedQuantile n z.2)

theorem pairQuantile_meas (n : ℕ) (hn : 0<n) : Measurable (pairQuantile n) :=
  ((quantile_meas n hn).comp measurable_fst).prodMk ((quantile_meas n hn).comp measurable_snd)

theorem pairQuantile_law (n : ℕ) (hn : 0<n) : gaussian2.map (pairQuantile n) = jointSumLaw n := by
  unfold gaussian2 pairQuantile jointSumLaw
  change Measure.map (Prod.map (normalizedQuantile n) (normalizedQuantile n)) _ = _
  rw [←Measure.map_prod_map _ _ (quantile_meas n hn) (quantile_meas n hn)]
  rw [actual_quantile_pushforward n hn]

end HermiteGap
