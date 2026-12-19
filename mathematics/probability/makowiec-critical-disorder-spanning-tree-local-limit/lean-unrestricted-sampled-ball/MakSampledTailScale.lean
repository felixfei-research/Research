import MakNestedSampledScale
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
namespace MakWindow

theorem finite_long_marked_root_tight
    (tail : ℕ→ℕ→ℝ≥0∞) (loss : ℕ→ℕ→ℝ≥0∞)
    (long : ℕ→ℝ≥0∞) (weight : ℕ→ℝ≥0∞)
    (hl : ∀ δ>0,∀ᶠ k in atTop,∀ᶠ n in atTop,loss k n≤δ)
    (hc : Tendsto long atTop (𝓝 0))
    (hw : ∀ k,weight k≠∞)
    (hb : ∀ k R,∀ᶠ n in atTop,tail n R ≤ loss k n + weight k * long R) :
    ∀ δ>0,∀ᶠ R in atTop,∀ᶠ n in atTop,tail n R≤δ := by
  intro δ hδ
  have hδ₂ : 0<δ/2 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨k,hk⟩ := (hl (δ/2) hδ₂).exists
  have hP : Tendsto (fun R => weight k * long R) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (ENNReal.Tendsto.const_mul (a:=weight k) hc (Or.inr (hw k)))
  have ha := (ENNReal.nhds_zero_basis_Iic.tendsto_right_iff.mp hP) (δ/2) hδ₂
  filter_upwards [ha] with R hR
  filter_upwards [hb k R,hk] with n hBn hLn
  exact hBn.trans ((add_le_add hLn hR).trans_eq (ENNReal.add_halves δ))

end MakWindow
