import GranularLocalMain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope

open Filter Set MeasureTheory
open scoped Topology Interval
namespace GranularLocal

def LocalWeakLogHistory (F g : Vel→ℝ) (Γ : ℝ) (f : ℝ→Vel→ℝ) : Prop :=
  ∃ H : ℝ→ℝ, H 0=Γ ∧ Measurable H ∧ ContinuousWithinAt H (Ici 0) 0 ∧
    (∀ᶠ t : ℝ in 𝓝[>] 0, (∫ v, (f t v-F v)*testLog F g v)=∫ s in 0..t, H s) ∧
    (∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v,0≤f t v) ∧
    Integrable (fun v => entropyDensity (g v) (F v)) volume ∧
    (∀ᶠ t : ℝ in 𝓝[>] 0, Integrable (fun v => entropyDensity (g v) (f t v)) volume) ∧
    (∀ᶠ t : ℝ in 𝓝[>] 0, Integrable (fun v => (f t v-F v)*testLog F g v) volume)

theorem localWeakLogHistory_dini {F g : Vel→ℝ} {Γ : ℝ} {f : ℝ→Vel→ℝ}
    (hg : ∀ v,0<g v) (hF : ∀ v,0<F v) (hw : LocalWeakLogHistory F g Γ f) :
    ∀ a : ℝ,a<Γ → ∀ᶠ t : ℝ in 𝓝[>] 0,
      a<(relativeEntropy volume (f t) g-relativeEntropy volume F g)/t := by
  obtain ⟨H,hH,hmeas,hcont,heq,hf,h₀,hint,hlog⟩ := hw
  have hd := intervalIntegral.integral_hasDerivWithinAt_right
    (s:=Ici (0:ℝ)) (t:=Ioi (0:ℝ)) (IntervalIntegrable.refl : IntervalIntegrable H volume 0 0)
    (hmeas.stronglyMeasurable.stronglyMeasurableAtFilter) (hcont.mono Ioi_subset_Ici_self)
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi_self : (0:ℝ)∉Ioi 0)).mp hd.Ioi_of_Ici
  have hs : Tendsto (fun t : ℝ => (∫ s in 0..t,H s)/t) (𝓝[>] 0) (𝓝 Γ) := by
    simpa [slope_fun_def,hH,div_eq_inv_mul] using ht
  apply weak_log_test_positive_entropy_dini volume f F g Γ hg hF hf h₀ hint hlog
  exact hs.congr' (heq.mono (fun t ht => congrArg (fun x : ℝ => x/t) ht.symm))

end GranularLocal
