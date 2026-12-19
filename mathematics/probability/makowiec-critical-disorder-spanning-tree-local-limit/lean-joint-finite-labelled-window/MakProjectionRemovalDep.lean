import MakProjectionVisible

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace MakWindow
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {V : ℕ→Type*} [∀ n,DecidableEq (V n)]

/-- Removal of true transfer-current regularization. On the finite side the
small quantity is the actual rooted incident projection error from Eq.(1)
and Eq.(3); on the limiting side strong wired convergence is enough for a
finite observed vector, and no second-moment hypothesis at limit is needed. -/
theorem choose_projection_removal_dependent {μ : Measure Ω}
    (K : ℕ→Ω→I→I→ℝ) (Q : ℕ→ℕ→Ω→I→I→ℝ)
    (L : Ω→I→I→ℝ) (Lε : ℕ→Ω→I→I→ℝ)
    (B B₂ : ∀ n,Ω→V n→Finset (V n)) (root : ∀ n,Ω→V n) (ep : ∀ n,Ω→I→V n)
    (err : ∀ _ n,Ω→V n→ℝ≥0∞)
    (hFin : ∀ k n,WindowVisibility μ (K n) (Q k n) (B n) (B₂ n) (root n) (ep n) (err k n))
    (hSize : ∀ δ>(0:ℝ≥0∞), ∃ M : ℕ, ∀ᶠ n in atTop, μ {ω | M < (B₂ n ω (root n ω)).card}≤δ)
    (hMean : ∀ δ>(0:ℝ≥0∞), ∀ᶠ k in atTop, ∀ᶠ n in atTop, (∫⁻ ω,err k n ω (root n ω) ∂μ) ≤ δ)
    (hInf : TendstoInMeasure μ Lε atTop L) :
    ∀ t>(0:ℝ), ∀ δ>(0:ℝ≥0∞), ∃ k,
      μ {ω | t≤dist (Lε k ω) (L ω)}≤δ ∧
      ∀ᶠ n in atTop, μ {ω | t≤dist (K n ω) (Q k n ω)}≤δ := by
  intro t ht δ hδ
  have hd : 0<δ/2 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨M,hM⟩ := hSize _ hd
  let D : ℝ≥0∞ := (M:ℝ≥0∞)+1
  have hD0 : D≠0 := (lt_of_lt_of_le zero_lt_one le_add_self).ne'
  have hDT : D≠∞ := by simp [D]
  have hDM : (M:ℝ≥0∞)≤D := le_self_add
  have hT0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have hTT := ENNReal.ofReal_ne_top (r := t)
  let η := δ/2/D*ENNReal.ofReal t
  have hη : 0<η := ENNReal.mul_pos (ENNReal.div_pos hd.ne' hDT).ne' hT0
  have hl := (tendstoInMeasure_iff_dist.mp hInf) t ht
  have hl' := (ENNReal.nhds_zero_basis_Iic.tendsto_right_iff.mp hl) δ hδ
  obtain ⟨k,hk,hk'⟩ := (hl'.and (hMean η hη)).exists
  refine ⟨k,hk,?_⟩
  filter_upwards [hM,hk'] with n hn hn'
  have hbound : (M:ℝ≥0∞)*((∫⁻ ω,err k n ω (root n ω) ∂μ)/ENNReal.ofReal t) ≤ δ/2 := by
    have h : (∫⁻ ω,err k n ω (root n ω) ∂μ)/ENNReal.ofReal t ≤ δ/2/D :=
      (ENNReal.div_le_iff hT0 hTT).mpr hn'
    calc
      _ ≤ D*(δ/2/D) := mul_le_mul' hDM h
      _ = δ/2 := by rw [mul_comm,ENNReal.div_mul_cancel hD0 hDT]
  exact ((hFin k n).measure_bound M ht).trans
    ((add_le_add hn hbound).trans_eq (ENNReal.add_halves δ))

end MakWindow
