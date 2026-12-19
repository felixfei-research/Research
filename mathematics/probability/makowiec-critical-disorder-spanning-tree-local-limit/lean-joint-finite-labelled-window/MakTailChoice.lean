import MakPWITRootLiteral
open Filter
open scoped ENNReal Topology
namespace MakWindow

theorem long_then_degree_budget_zero
    (cost : ℕ→ℕ→ℕ→ℝ≥0∞) (cost₀ : ℕ→ℕ→ℝ≥0∞)
    {a : ℝ} (ha : 0≤a) (L A : ℕ→ℝ) (hL : ∀ r,0≤L r)
    (hA : ∀ r,0≤A r)
    (hL0 : Tendsto L atTop (𝓝 0))
    (hn : ∀ r D,0<D → ∀ᶠ n in atTop,
      cost r D n ≤ ENNReal.ofReal (a*(L r+2*(A r/(D:ℝ)))))
    (h₀ : ∀ r D,0<D →
      cost₀ r D ≤ ENNReal.ofReal (a*(L r+2*(A r/(D:ℝ))))) :
    ∀ Rmin,∀ δ>(0:ℝ),∃ r≥Rmin,∃ D>0,
      cost₀ r D ≤ ENNReal.ofReal δ ∧
      ∀ᶠ n in atTop,cost r D n ≤ ENNReal.ofReal δ := by
  intro Rmin δ hδ
  let t := δ/(a+1)
  have ht : 0<t := div_pos hδ (by positivity)
  obtain ⟨r,hr,hLsmall⟩ := ((eventually_ge_atTop Rmin).and
    (hL0.eventually (gt_mem_nhds (half_pos ht)))).exists
  obtain ⟨D,hD'⟩ := exists_nat_gt (4*A r/t+1)
  have hDen : (0:ℝ)<(D:ℝ) := by linarith [div_nonneg (show 0≤4*A r from mul_nonneg (by norm_num) (hA r)) ht.le]
  have hD : 0<D := Nat.cast_pos.mp hDen
  have hbound : a*(L r+2*(A r/(D:ℝ))) ≤ δ := by
    have hT : t*(a+1)=δ := div_mul_cancel₀ _ (by positivity)
    have hs : A r/(D:ℝ) ≤ t/4 := by
      apply (div_le_iff₀ hDen).mpr
      have hh : 4*A r/t < (D:ℝ) := by linarith
      have hh' := (div_lt_iff₀ ht).mp hh
      linarith
    have hb : L r+2*(A r/(D:ℝ)) ≤ t := by linarith
    have hh := mul_le_mul_of_nonneg_left hb ha
    nlinarith
  have hb := ENNReal.ofReal_le_ofReal hbound
  refine ⟨r,hr,D,hD,(h₀ r D hD).trans hb,?_⟩
  exact (hn r D hD).mono fun n h => h.trans hb

end MakWindow
