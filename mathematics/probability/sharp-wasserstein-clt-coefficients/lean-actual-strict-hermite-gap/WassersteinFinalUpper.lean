import WassersteinCouplingLimit
import WassersteinCostLp

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap

def scaledActualWp (p : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1/scale (n+1)) * actualWasserstein p gaussian2 (jointSumLaw (n+1))

theorem transport_limit_eventual_upper (T : ℕ→Plane→Plane) (V : Plane→E2)
    (p : ℝ≥0∞) (hp : 1≤p) (hm : ∀ n, Measurable (T n)) (hv : Measurable V)
    (hT : ∀ᶠ n in atTop, MeasurePreserving (T n) gaussian2 gaussian2)
    (hD : Tendsto (fun n => eLpNorm (transportedVelocity T n - V) p gaussian2) atTop (𝓝 0))
    (K : ℝ≥0∞) (hK : eLpNorm V p gaussian2 < K) :
    ∀ᶠ n in atTop, scaledActualWp p n < K := by
  have hV : eLpNorm V p gaussian2 ≠ ⊤ := (hK.trans_le le_top).ne
  have hDE := hD.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => eLpNorm V p gaussian2) atTop (𝓝 (eLpNorm V p gaussian2)))
  have hD' : Tendsto (fun n => eLpNorm (transportedVelocity T n - V) p gaussian2 + eLpNorm V p gaussian2)
      atTop (𝓝 (eLpNorm V p gaussian2)) := by simpa using hDE
  filter_upwards [hT,hD'.eventually (Iio_mem_nhds hK)] with n Hn Hk
  have ht := hm n
  have hQ := pairQuantile_meas (n+1) (by omega)
  have hQ' : Measurable (fun z => pairQuantile (n+1) (T n z)) := hQ.comp ht
  have hF : Measurable (transportedVelocity T n) := by
    let Q := fun z => pairQuantile (n+1) (T n z)
    have Xm : Measurable (fun z => ((Q z).1-z.1)/scale (n+1)) :=
      ((measurable_fst.comp hQ').sub measurable_fst).div_const _
    have Ym : Measurable (fun z => ((Q z).2-z.2)/scale (n+1)) :=
      ((measurable_snd.comp hQ').sub measurable_snd).div_const _
    have H : Continuous (fun z : Plane => E2mk z.1 z.2) := by
      unfold E2mk
      fun_prop
    exact H.measurable.comp (Xm.prodMk Ym)
  have hc := actual_scaled_cost_upper p (T n) Hn n
  change scaledActualWp p n ≤ eLpNorm (transportedVelocity T n) p gaussian2 at hc
  refine hc.trans_lt ?_
  have e : transportedVelocity T n = (transportedVelocity T n-V)+V := by abel
  conv_lhs => rw [e]
  exact (eLpNorm_add_le (hF.sub hv).aestronglyMeasurable hv.aestronglyMeasurable hp).trans_lt Hk

end HermiteGap
