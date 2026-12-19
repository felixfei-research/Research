import MakCutErrorsSmall
open MeasureTheory Filter Finset
open scoped ENNReal Topology
namespace MakWindow

/-- Simultaneous cutoff choice for genuine missing-slot probability and
true retained-current removal. The same cost threshold and degree cap
work on finite and limiting models. -/
theorem choose_physical_cut_moments
    (g : ℕ→ℕ→ℕ→ℝ≥0∞) (g₀ : ℕ→ℕ→ℝ≥0∞)
    (err : ℕ→ℕ→ℕ→ℝ≥0∞) (err₀ : ℕ→ℕ→ℝ≥0∞)
    (a : ℝ) (ha : 0≤a) (L A : ℕ→ℝ) (hL : ∀ r,0≤L r)
    (hA : ∀ r,0≤A r) (hL0 : Tendsto L atTop (𝓝 0))
    (hn : ∀ r D,0<D → ∀ᶠ n in atTop,
      g r D n≤ENNReal.ofReal (A r/(D:ℝ)) ∧
      err r D n≤ENNReal.ofReal (a*(L r+2*(A r/(D:ℝ)))))
    (h₀ : ∀ r D,0<D →
      g₀ r D≤ENNReal.ofReal (A r/(D:ℝ)) ∧
      err₀ r D≤ENNReal.ofReal (a*(L r+2*(A r/(D:ℝ))))) :
    ∀ Rmin,∀ δ>(0:ℝ),∃ r≥Rmin,∃ D>0,
      g₀ r D≤ENNReal.ofReal δ ∧ err₀ r D≤ENNReal.ofReal δ ∧
      ∀ᶠ n in atTop,g r D n≤ENNReal.ofReal δ ∧ err r D n≤ENNReal.ofReal δ := by
  let c := a+1
  have hc : 0≤c := by positivity
  have hbound (r D : ℕ) : ENNReal.ofReal (A r/(D:ℝ)) ≤
      ENNReal.ofReal (c*(L r+2*(A r/(D:ℝ)))) := by
    apply ENNReal.ofReal_le_ofReal
    have hq : 0≤A r/(D:ℝ) := div_nonneg (hA _) (by positivity)
    have hp : 0≤a*(L r+2*(A r/(D:ℝ))) :=
      mul_nonneg ha (add_nonneg (hL _) (by positivity))
    dsimp [c]
    nlinarith [hL r]
  have hbound' (r D : ℕ) : ENNReal.ofReal (a*(L r+2*(A r/(D:ℝ)))) ≤
      ENNReal.ofReal (c*(L r+2*(A r/(D:ℝ)))) := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (by dsimp [c]; linarith)
      (add_nonneg (hL _) (mul_nonneg (by norm_num) (div_nonneg (hA _) (by positivity))))
  have hf (r D : ℕ) (hD : 0<D) : ∀ᶠ n in atTop,
      max (g r D n) (err r D n)≤ENNReal.ofReal (c*(L r+2*(A r/(D:ℝ)))) :=
    (hn r D hD).mono fun n h => max_le (h.1.trans (hbound r D)) (h.2.trans (hbound' r D))
  have hLimBudget (r D : ℕ) (hD : 0<D) : max (g₀ r D) (err₀ r D)≤
      ENNReal.ofReal (c*(L r+2*(A r/(D:ℝ)))) :=
    max_le ((h₀ r D hD).1.trans (hbound r D)) ((h₀ r D hD).2.trans (hbound' r D))
  intro Rmin δ hδ
  obtain ⟨r,hr,D,hD,hLim,hFin⟩ := long_then_degree_budget_zero
    (fun r D n => max (g r D n) (err r D n)) (fun r D => max (g₀ r D) (err₀ r D))
    hc L A hL hA hL0 hf hLimBudget Rmin δ hδ
  exact ⟨r,hr,D,hD,le_of_max_le_left hLim,le_of_max_le_right hLim,
    hFin.mono fun _ h => ⟨le_of_max_le_left h,le_of_max_le_right h⟩⟩

end MakWindow
