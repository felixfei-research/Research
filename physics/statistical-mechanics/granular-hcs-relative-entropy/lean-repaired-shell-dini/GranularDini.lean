import GranularWeakKernel
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Filter Set MeasureTheory
open scoped Topology
namespace GranularLocal

noncomputable def entropyCore (r : ℝ) : ℝ := r*Real.log r-r+1

theorem entropy_core_support {x y : ℝ} (hx : 0≤x) (hy : 0<y) :
    entropyCore y + Real.log y*(x-y) ≤ entropyCore x := by
  unfold entropyCore
  by_cases hz : x=0
  · rw [hz]
    linarith
  have hx' : 0<x := lt_of_le_of_ne hx (Ne.symm hz)
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx')) hx
  rw [Real.log_div hy.ne' hz] at hh
  have hxy : x*(y/x-1)=y-x := by rw [mul_sub, mul_one,← mul_div_assoc,mul_div_cancel_left₀ _ hz]
  rw [hxy] at hh
  nlinarith only [hh]

noncomputable def entropyDensity (g f : ℝ) : ℝ := g*entropyCore (f/g)

theorem entropy_density_support {g f₀ f : ℝ} (hg : 0<g) (hf₀ : 0<f₀) (hf : 0≤f) :
    entropyDensity g f₀ + (f-f₀)*Real.log (f₀/g) ≤ entropyDensity g f := by
  have h := mul_le_mul_of_nonneg_left
    (entropy_core_support (div_nonneg hf hg.le) (div_pos hf₀ hg)) hg.le
  unfold entropyDensity
  rw [mul_add] at h
  have hm : g*(Real.log (f₀/g)*(f/g-f₀/g)) =
      (f-f₀)*Real.log (f₀/g) := by field_simp
  rw [hm] at h
  exact h

noncomputable def relativeEntropy (m : Measure Vel) (f g : Vel→ℝ) : ℝ :=
  ∫ v, entropyDensity (g v) (f v) ∂m

noncomputable def testLog (f₀ g : Vel→ℝ) (v : Vel) : ℝ := Real.log (f₀ v/g v)

theorem relative_entropy_support_integrated (m : Measure Vel)
    (f f₀ g : Vel→ℝ) (hg : ∀ v, 0<g v) (hf₀ : ∀v,0<f₀ v) (hf : ∀v,0≤f v)
    (h₀ : Integrable (fun v => entropyDensity (g v) (f₀ v)) m)
    (h₁ : Integrable (fun v => entropyDensity (g v) (f v)) m)
    (h₂ : Integrable (fun v => (f v-f₀ v)*testLog f₀ g v) m) :
    (∫ v, (f v-f₀ v)*testLog f₀ g v ∂m) ≤ relativeEntropy m f g-relativeEntropy m f₀ g := by
  have h := integral_mono (h₀.add h₂) h₁ (fun v => entropy_density_support (hg v) (hf₀ v) (hf v))
  unfold relativeEntropy
  rw [integral_add' h₀ h₂] at h
  linarith

/-- Exactly the compact fixed log-test supporting argument, on the half-line;
it does not prescribe an entropy chain rule for the physical solution. -/
theorem weak_log_test_positive_entropy_dini
    (m : Measure Vel) (f : ℝ→Vel→ℝ) (f₀ g : Vel→ℝ) (Γ : ℝ)
    (hg : ∀ v,0<g v) (hf₀ : ∀v,0<f₀ v)
    (hf : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v,0≤f t v)
    (h₀ : Integrable (fun v => entropyDensity (g v) (f₀ v)) m)
    (hfInt : ∀ᶠ t : ℝ in 𝓝[>] 0, Integrable (fun v => entropyDensity (g v) (f t v)) m)
    (hlog : ∀ᶠ t : ℝ in 𝓝[>] 0, Integrable (fun v => (f t v-f₀ v)*testLog f₀ g v) m)
    (hweak : Tendsto (fun t : ℝ => (∫ v, (f t v-f₀ v)*testLog f₀ g v ∂m)/t) (𝓝[>] 0) (𝓝 Γ)) :
    ∀ a : ℝ, a<Γ → ∀ᶠ t : ℝ in 𝓝[>] 0,
      a < (relativeEntropy m (f t) g-relativeEntropy m f₀ g)/t := by
  intro a ha
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, t∈Ioi (0:ℝ) := self_mem_nhdsWithin
  filter_upwards [hpos,hf,hfInt,hlog,hweak.eventually_const_lt ha] with t ht hf' hi hl ha'
  have hs := relative_entropy_support_integrated m (f t) f₀ g hg hf₀ hf' h₀ hi hl
  exact ha'.trans_le (div_le_div_of_nonneg_right hs ht.le)

end GranularLocal
