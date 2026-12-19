import MakActualRetainedVisibility

open Filter MeasureTheory Set
open scoped ENNReal
namespace MakWindow
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

/-- Two simultaneous error mechanisms: deletion of a slot and changed
transfer-current on retained slots. The local comparison consumes only
root incident means and the unmarked doubled-window size tail. -/
theorem choose_deletion_with_bad {μ : Measure Ω}
    (K : ℕ→Ω→I→I→ℝ) (L : Ω→I→I→ℝ)
    (A : ℕ→ℕ→Ω→I→I→ℝ) (B : ℕ→Ω→I→I→ℝ)
    (size : ℕ→ℕ→ℝ≥0∞) (size₀ : ℕ→ℝ≥0∞)
    (gone : ℕ→ℕ→ℝ≥0∞) (gone₀ : ℕ→ℝ≥0∞)
    (err : ℕ→ℕ→ℝ≥0∞) (err₀ : ℕ→ℝ≥0∞)
    (hSize : ∀ δ>(0:ℝ≥0∞),∃ M,size₀ M≤δ ∧ ∀ᶠ n in atTop,size M n≤δ)
    (hSmall : ∀ δ>(0:ℝ≥0∞),∃ m,gone₀ m≤δ ∧ err₀ m≤δ ∧
      ∀ᶠ n in atTop,gone m n≤δ ∧ err m n≤δ)
    (hFin : ∀ m n M t,0<t →
      μ {ω | t≤dist (K n ω) (A m n ω)} ≤ (size M n + size M n) +
         (M:ℝ≥0∞)*(gone m n+err m n/ENNReal.ofReal t))
    (hLim : ∀ m M t,0<t →
      μ {ω | t≤dist (B m ω) (L ω)} ≤ (size₀ M+size₀ M) +
        (M:ℝ≥0∞)*(gone₀ m+err₀ m/ENNReal.ofReal t)) :
    ∀ t>(0:ℝ), ∀ δ>(0:ℝ≥0∞), ∃ m,
      μ {ω | t≤dist (B m ω) (L ω)}≤δ ∧
      ∀ᶠ n in atTop, μ {ω | t≤dist (K n ω) (A m n ω)}≤δ := by
  intro t ht δ hδ
  let half := δ/2
  let quarter := half/2
  have hhalf : 0<half := ENNReal.div_pos hδ.ne' (by norm_num)
  have hquarter : 0<quarter := ENNReal.div_pos hhalf.ne' (by norm_num)
  obtain ⟨M,hM₀,hM⟩ := hSize quarter hquarter
  let D : ℝ≥0∞ := (M:ℝ≥0∞)+1
  have hD0 : D≠0 := (lt_of_lt_of_le zero_lt_one le_add_self).ne'
  have hDT : D≠∞ := by simp [D]
  have hDM : (M:ℝ≥0∞)≤D := le_self_add
  let t' := ENNReal.ofReal t
  have ht0 : 0<t' := ENNReal.ofReal_pos.mpr ht
  have htTop : t'≠∞ := ENNReal.ofReal_ne_top
  let z := quarter/D
  let η := min z (z*t')
  have hη : 0<η := lt_min (ENNReal.div_pos hquarter.ne' hDT)
    (ENNReal.mul_pos (ENNReal.div_pos hquarter.ne' hDT).ne' ht0.ne')
  obtain ⟨m,hg₀,he₀,hSmall'⟩ := hSmall η hη
  have hcombined (g e : ℝ≥0∞) (hg : g≤η) (he : e≤η) :
      (M:ℝ≥0∞)*(g+e/t') ≤ half := by
    have hg' : g≤z := hg.trans (min_le_left _ _)
    have he' : e/t'≤z := (ENNReal.div_le_iff ht0.ne' htTop).mpr
      (he.trans (min_le_right _ _))
    have hz : (M:ℝ≥0∞)*z ≤ quarter := by
      calc
        _ ≤ D*z := mul_le_mul_right' hDM _
        _ = quarter := by rw [mul_comm, show z=quarter/D from rfl, ENNReal.div_mul_cancel hD0 hDT]
    rw [mul_add]
    exact (add_le_add ((mul_le_mul_left' hg' _).trans hz) ((mul_le_mul_left' he' _).trans hz)).trans_eq
      (ENNReal.add_halves half)
  have htwice (z : ℝ≥0∞) (hz : z≤quarter) : z+z≤half :=
    (add_le_add hz hz).trans_eq (ENNReal.add_halves half)
  refine ⟨m,?_,?_⟩
  · exact (hLim m M t ht).trans
      ((add_le_add (htwice _ hM₀) (hcombined _ _ hg₀ he₀)).trans_eq (ENNReal.add_halves δ))
  · filter_upwards [hM,hSmall'] with n hn hz
    exact (hFin m n M t ht).trans
      ((add_le_add (htwice _ hn) (hcombined _ _ hz.1 hz.2)).trans_eq (ENNReal.add_halves δ))

end MakWindow
