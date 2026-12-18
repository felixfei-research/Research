import BoseHistoryMeasure

open Set MeasureTheory
open scoped ENNReal Matrix
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 1200000

theorem continuous_site_factor (Q : ℕ) (β U μ : ℝ) :
    Continuous (factor Q β U μ) := by
  unfold factor
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro i
  exact Real.continuous_exp.comp
    ((continuous_const.mul continuous_id).mul (continuous_const (y := site U μ i.val)))

theorem continuous_marked_word {α : Type*} [TopologicalSpace α]
    (Q : ℕ) (β U μ J : ℝ) (m : ℕ) (t : α → ℝ) (ht : Continuous t)
    (times : Fin m → α → ℝ) (hc : ∀ k, Continuous (times k))
    (side marks : Fin m → Bool) :
    Continuous (fun x => word Q β U μ J (t x)
      (List.ofFn (fun i => ⟨times i x,side i,marks i⟩))) := by
  induction m generalizing t with
  | zero =>
    simpa [word] using (continuous_site_factor Q β U μ).comp (continuous_const.sub ht)
  | succ m ih =>
    simp only [List.ofFn_succ,word]
    let L := Real.sqrt (β*J) • ladder Q ((⟨0,side 0,marks 0⟩ : Event).up)
    change Continuous (fun x => word Q β U μ J (times 0 x)
      (List.ofFn (fun i => ⟨times i.succ x,side i.succ,marks i.succ⟩)) * L *
        factor Q β U μ (times 0 x - t x))
    exact ((ih (times 0) (hc 0) (fun k => times k.succ) (fun k => hc k.succ)
      (fun k => side k.succ) (fun k => marks k.succ)).matrix_mul (continuous_const (y := L))).matrix_mul
      ((continuous_site_factor Q β U μ).comp ((hc 0).sub ht))

end BoseTransfer
