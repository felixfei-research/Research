import WassersteinEdgeworth

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 800000

def lawCDF (n : ℕ) (x : ℝ) : ℝ := (normalizedSumLaw n).real (Iic x)
def gaussianCDF (x : ℝ) : ℝ := (gaussianReal 0 1).real (Iic x)

def lowerQuantile (H : ℝ → ℝ) (a : ℝ) : ℝ := sInf {x | a ≤ H x}

theorem quantile_bracket {H : ℝ → ℝ} (hH : Monotone H) {a l r : ℝ}
    (hl : H l < a) (hr : a ≤ H r) : l ≤ lowerQuantile H a ∧ lowerQuantile H a ≤ r := by
  have hlb : l ∈ lowerBounds {x | a ≤ H x} :=
    fun x hx => le_of_not_gt (fun h => (not_le_of_gt hl) (hx.trans (hH h.le)))
  exact ⟨le_csInf ⟨r,hr⟩ hlb, csInf_le ⟨l,hlb⟩ hr⟩

theorem centered_quantile_from_local_expansion (H : ℕ → ℝ → ℝ) (t : ℕ → ℝ)
    (x a b d : ℝ) (hd : 0 < d) (hm : ∀ n, Monotone (H n))
    (ht : ∀ᶠ n in atTop, 0 < t n)
    (hex : ∀ v : ℝ,
      Tendsto (fun n => (H n (x+t n*v)-a)/t n) atTop (𝓝 (d*(v-b)))) :
    Tendsto (fun n => (lowerQuantile (H n) a - x) / t n) atTop (𝓝 b) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let l := b-ε/2
  let r := b+ε/2
  have hleft : ∀ᶠ n in atTop, (H n (x+t n*l)-a)/t n < 0 := by
    have hh : d*(l-b)<0 := by dsimp [l]; nlinarith
    exact (hex l).eventually (Iio_mem_nhds hh)
  have hright : ∀ᶠ n in atTop, 0 < (H n (x+t n*r)-a)/t n := by
    have hh : 0<d*(r-b) := by dsimp [r]; nlinarith
    exact (hex r).eventually (Ioi_mem_nhds hh)
  filter_upwards [ht,hleft,hright] with n htn hl hr
  have hl' : H n (x+t n*l) < a := by
    have H := (div_lt_iff₀ htn).mp hl
    linarith
  have hr' : a ≤ H n (x+t n*r) := by
    have H := (lt_div_iff₀ htn).mp hr
    linarith
  obtain ⟨hL,hR⟩ := quantile_bracket (hm n) hl' hr'
  have hL' : l ≤ (lowerQuantile (H n) a-x)/t n := by
    rw [le_div_iff₀ htn]
    nlinarith
  have hR' : (lowerQuantile (H n) a-x)/t n ≤ r := by
    rw [div_le_iff₀ htn]
    nlinarith
  rw [Real.dist_eq,abs_lt]
  constructor <;> dsimp [l,r] at * <;> linarith

end HermiteGap
