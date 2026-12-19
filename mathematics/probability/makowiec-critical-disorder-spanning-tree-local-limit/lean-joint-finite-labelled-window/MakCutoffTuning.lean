import MakVisibleKernel
open MeasureTheory Filter
open scoped ENNReal

namespace MakWindow
variable {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]

/-- Choose size cap first, then choose the small rooted error, not conversely.
The actual matrix event bound is supplied by `visible_kernel_mtp_bound`;
this lemma performs the joint finite/limiting error selection without an
assumed uniform second moment. -/
theorem select_window_errors (μ : Measure Ω)
    (K : ℕ → Ω → X) (L : Ω → X)
    (A : ℕ → ℕ → Ω → X) (B : ℕ → Ω → X)
    (size : ℕ → ℕ → ℝ≥0∞) (size₀ : ℕ → ℝ≥0∞)
    (err : ℕ → ℕ → ℝ≥0∞) (err₀ : ℕ → ℝ≥0∞)
    (hSize : ∀ δ>(0:ℝ≥0∞), ∃ M, size₀ M≤δ ∧ ∀ᶠ n in atTop, size M n≤δ)
    (hErr : ∀ δ>(0:ℝ≥0∞), ∃ m, err₀ m≤δ ∧ ∀ᶠ n in atTop, err m n≤δ)
    (hFin : ∀ m n M t, 0<t →
      μ {ω | t≤dist (K n ω) (A m n ω)} ≤ size M n + (M:ℝ≥0∞)*(err m n / ENNReal.ofReal t))
    (hLim : ∀ m M t, 0<t →
      μ {ω | t≤dist (B m ω) (L ω)} ≤ size₀ M + (M:ℝ≥0∞)*(err₀ m / ENNReal.ofReal t)) :
    ∀ t>(0:ℝ), ∀ δ>(0:ℝ≥0∞), ∃ m,
      μ {ω | t≤dist (B m ω) (L ω)} ≤ δ ∧
      ∀ᶠ n in atTop, μ {ω | t≤dist (K n ω) (A m n ω)} ≤ δ := by
  intro t ht δ hδ
  have hd : 0<δ/2 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨M,hM₀,hM⟩ := hSize _ hd
  let D : ℝ≥0∞ := (M:ℝ≥0∞)+1
  have hD0 : D≠0 := (lt_of_lt_of_le zero_lt_one le_add_self).ne'
  have hDtop : D≠∞ := by simp [D,ENNReal.add_ne_top]
  have hM' : (M:ℝ≥0∞)≤D := le_self_add
  have hT0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have hTtop := ENNReal.ofReal_ne_top (r := t)
  let ε := δ/2/D*ENNReal.ofReal t
  have hε : 0<ε := ENNReal.mul_pos (ENNReal.div_pos hd.ne' hDtop).ne' (ENNReal.ofReal_pos.mpr ht).ne'
  obtain ⟨p,hp₀,hp⟩ := hErr ε hε
  have hbound (r : ℝ≥0∞) (hr : r≤ε) : (M:ℝ≥0∞)*(r/ENNReal.ofReal t) ≤ δ/2 := by
    have hh : r/ENNReal.ofReal t ≤ δ/2/D := (ENNReal.div_le_iff hT0 hTtop).mpr hr
    calc
      _ ≤ D*(δ/2/D) := mul_le_mul' hM' hh
      _ = δ/2 := by rw [mul_comm,ENNReal.div_mul_cancel hD0 hDtop]
  refine ⟨p,?_,?_⟩
  · exact (hLim p M t ht).trans ((add_le_add hM₀ (hbound _ hp₀)).trans_eq (ENNReal.add_halves δ))
  · filter_upwards [hM,hp] with n hn hn'
    exact (hFin p n M t ht).trans ((add_le_add hn (hbound _ hn')).trans_eq (ENNReal.add_halves δ))
end MakWindow
