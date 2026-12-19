import BBMCriticalAngular
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace BBMConvergent

theorem actual_no_crossing_direction {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {E : Set Ω}
    {M Z W : ℕ→Ω→ℝ} {Mlim Zlim : Ω→ℝ} {a c b : ℕ→ℝ}
    (hM : ∀ n,Measurable (M n)) (hZ : ∀ n, Measurable (Z n))
    (hMl : ∀ᵐ ω ∂μ.restrict E,Tendsto (fun n=>M n ω) atTop (𝓝 (Mlim ω)))
    (hZl : ∀ᵐ ω ∂μ.restrict E,Tendsto (fun n=>Z n ω) atTop (𝓝 (Zlim ω)))
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (htight : ∀ ε : ℝ≥0∞,0<ε → ∃ R > (0:ℝ), ∀ n,
      μ.restrict E {ω | R≤ |c n * W n ω|}≤ε)
    (hcmp : ∀ n, ∀ᵐ ω ∂μ.restrict E,
      0≤M n ω-Z n ω ∧ M n ω-Z n ω≤a n*|c n*W n ω|+b n*Z n ω) :
    Mlim =ᵐ[μ.restrict E] Zlim := by
  let ν := μ.restrict E
  let f := fun n ω => M n ω-Z n ω
  let r := fun n ω => b n*Z n ω
  have hlim : ∀ᵐ ω ∂ν,Tendsto (fun n=>f n ω) atTop (𝓝 (Mlim ω-Zlim ω)) := by
    filter_upwards [hMl,hZl] with ω hω hω'
    exact hω.sub hω'
  have hrlim : ∀ᵐ ω ∂ν,Tendsto (fun n=>r n ω) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hZl] with ω hω
    simpa [r] using hb.mul hω
  have hr : TendstoInMeasure ν r atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (measurable_const.mul (hZ n)).aestronglyMeasurable) hrlim
  have hf : TendstoInMeasure ν f atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm] at hr ⊢
    intro ε hε
    apply ENNReal.tendsto_nhds_zero.2
    intro η hη
    have hη' : 0 < η/2 := ENNReal.div_pos hη.ne' (by norm_num)
    obtain ⟨R,hR,hR'⟩ := htight (η/2) hη'
    have hA : ∀ᶠ n in atTop, |a n| * R < ε/2 := by
      have H : Tendsto (fun n => |a n| * R) atTop (𝓝 (0:ℝ)) := by simpa using ha.abs.mul_const R
      exact H.eventually_lt_const (by linarith)
    have hrr := (ENNReal.tendsto_nhds_zero.1 (hr (ε/2) (by linarith))) (η/2) hη'
    filter_upwards [hA,hrr] with n hn hnr
    have hsub : ∀ᵐ ω ∂ν, ω ∈ {ω | ε≤‖f n ω-(0:ℝ)‖} →
        ω∈{ω | R≤ |c n*W n ω|}∪{ω | ε/2≤‖r n ω-(0:ℝ)‖} := by
      filter_upwards [hcmp n] with ω hc he
      by_contra hh
      have ht1 : |c n*W n ω|<R := lt_of_not_ge (fun hmem => hh (Or.inl hmem))
      have ht2 : |r n ω|<ε/2 := by
        apply lt_of_not_ge
        intro H
        apply hh
        exact Or.inr (by simpa [Real.norm_eq_abs] using H)
      have ht3 : a n*|c n*W n ω|<ε/2 := calc
        _ ≤ |a n| * |c n*W n ω| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
        _ ≤ |a n| * R := mul_le_mul_of_nonneg_left ht1.le (abs_nonneg _)
        _ < _ := hn
      have he' : ε≤M n ω-Z n ω := by simpa [f,Real.norm_eq_abs,abs_of_nonneg hc.1] using he
      have hx : b n*Z n ω≤|r n ω| := le_abs_self _
      linarith only [hc.2,ht2,ht3,he',hx]
    calc
      _ ≤ ν ({ω | R≤ |c n*W n ω|}∪{ω | ε/2≤‖r n ω-(0:ℝ)‖}) := measure_mono_ae hsub
      _ ≤ ν {ω | R≤ |c n*W n ω|}+ν {ω | ε/2≤‖r n ω-(0:ℝ)‖} := measure_union_le _ _
      _ ≤ η/2+η/2 := add_le_add (hR' n) hnr
      _ = η := ENNReal.add_halves _
  have hfm : TendstoInMeasure ν f atTop (fun ω=>Mlim ω-Zlim ω) :=
    tendstoInMeasure_of_tendsto_ae (fun n => ((hM n).sub (hZ n)).aestronglyMeasurable) hlim
  filter_upwards [tendstoInMeasure_ae_unique hfm hf] with ω hω
  exact sub_eq_zero.mp hω

theorem actual_countable_no_crossing_angular {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) [IsFiniteMeasure μ] (σ : Measure Θ) [IsFiniteMeasure σ]
    {E : ℕ→Set Ω} (hE : ∀ k,MeasurableSet (E k))
    (hCover : ∀ᵐ ω ∂μ, ∃ k,ω∈E k) {M : ℕ→Ω×Θ→ℝ} {Z : Ω×Θ→ℝ}
    (hM : ∀ k,Measurable (M k)) (hZ : Measurable Z)
    (hEq : ∀ k θ, (fun ω=>M k (ω,θ)) =ᵐ[μ.restrict (E k)] (fun ω=>Z (ω,θ)))
    {L : ℝ→ℝ} {p : ℝ}
    (hInt : ∀ k,∀ᵐ ω ∂μ, (∫⁻ θ,criticalCost L p (M k (ω,θ)) ∂σ)≠⊤) :
    ∀ᵐ ω ∂μ, (∫⁻ θ,criticalCost L p (Z (ω,θ)) ∂σ)≠⊤ := by
  have hF (k : ℕ) : ∀ᵐ ω ∂μ, ω∈E k → ∀ᵐ θ ∂σ,M k (ω,θ)=Z (ω,θ) := by
    have hu : ∀ᵐ θ ∂σ,∀ᵐ ω ∂μ.restrict (E k), M k (ω,θ)=Z (ω,θ) :=
      Eventually.of_forall (hEq k)
    have hm : MeasurableSet {w : Ω×Θ | M k w=Z w} := measurableSet_eq_fun (hM k) hZ
    rw [← Measure.ae_ae_comm hm] at hu
    exact (ae_restrict_iff' (hE k)).1 hu
  filter_upwards [hCover, ae_all_iff.2 hF, ae_all_iff.2 hInt] with ω hω hf hi
  obtain ⟨k,hk⟩ := hω
  rw [← lintegral_congr_ae ((hf k hk).mono (fun _ h => congrArg (criticalCost L p) h))]
  exact hi k

end BBMConvergent
