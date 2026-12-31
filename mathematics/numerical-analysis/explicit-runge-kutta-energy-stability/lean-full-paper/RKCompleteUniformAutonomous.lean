import RKClassicalSmoothSemantics
import RKHistoryPhysicalBridge
import RKClockOneFieldHistory
import RKChronologicalReduction
import RKBoundedCertificateNecessity
open Filter Set Metric
open scoped Topology BigOperators InnerProductSpace Matrix
namespace RKFullPaper
open RKUniform
noncomputable section

def RowSum {n} (A : Tableau n) : Prop := ∀ i, A.c i=∑ j,A.a i j

def FixedAuto {n} (A : Tableau n) (h L : ℝ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : E) (f : E → E), (∀ x, ⟪x,f x⟫_ℝ≤0) →
    (∀ x y, ‖f x-f y‖≤L*‖x-y‖) → ‖step A 0 h u (fun _ x=>f x)‖≤‖u‖

def FixedNonauto {n} (A : Tableau n) (h L : ℝ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (t : ℝ) (u : E) (f : ℝ → E → E), (∀ s x, ⟪x,f s x⟫_ℝ≤0) →
    (∀ s x y, ‖f s x-f s y‖≤L*‖x-y‖) → ‖step A t h u f‖≤‖u‖

def UniformAuto {n} (A : Tableau n) (ρ : ℝ) : Prop :=
  ∀ h L, 0<h → 0<L → h*L≤ρ → FixedAuto A h L

theorem smooth_order_two_scalar {n} (A : Tableau n) (hh : SmoothClassicalOrder A 2) :
    RKClockHistory.ClassicalOrderTwoScalar (clockTableau A) := by
  intro f y hf hy
  obtain ⟨C,δ,hC,hδ,hb⟩ := hh ℝ f y 0 (fun m=>hf.contDiffAt.of_le (by simp)) hy
  refine ⟨C,δ,hC,hδ,fun h hp hd=>?_⟩
  simpa [clock_step_eq,Real.norm_eq_abs] using hb h hp hd

theorem smooth_order_five_clock_plane {n} (A : Tableau n) (hh : SmoothClassicalOrder A 5) :
    RKClockHistory.classicalOrderAtLeastFivePlane (clockTableau A) := by
  intro f y t hf hy
  obtain ⟨C,δ,hC,hδ,hb⟩ := hh RKClockHistory.Plane5 f y t (fun m=>hf.contDiffAt.of_le (by simp)) hy
  exact ⟨C,δ,hC,hδ,fun h hp hd=>by rw [clock_step_eq]; exact hb h hp hd⟩

theorem fixed_autonomous_iff_nonautonomous {n} (A : Tableau n) (hr : RowSum A)
    (ho : SmoothClassicalOrder A 2) (h L : ℝ) (hh : 0<h) (hL : 0<L) :
    FixedAuto A h L ↔ FixedNonauto A h L := by
  have H := RKClockHistory.rk_fixed_step_autonomous_iff_nonautonomous (clockTableau A) hr
    (smooth_order_two_scalar A ho) h L hh hL
  have hA : FixedAuto A h L ↔ RKClockHistory.FixedStepAutonomousStable (clockTableau A) h L := by
    constructor <;> intro h0 E _ _ _ u f hSem hLip
    · rw [clock_step_eq]; exact h0 E u f hSem hLip
    · rw [← clock_step_eq]; exact h0 E u f hSem hLip
  have hN : FixedNonauto A h L ↔ RKClockHistory.FixedStepNonautonomousStable (clockTableau A) h L := by
    constructor <;> intro h0 E _ _ _ t u f hSem hLip
    · rw [clock_step_eq]; exact h0 E t u f hSem hLip
    · rw [← clock_step_eq]; exact h0 E t u f hSem hLip
  exact hA.trans (H.trans hN.symm)

theorem ten_uniform_positive : ActualUniform tenTableau (1/2048) := by
  intro E _ _ _ t h L u f hh hL hcfl hSem hLip
  rw [ten_step_eq]
  exact RK10.energy_stable t h L u f hh hL hcfl hSem hLip

theorem semibounded_zero_state_lipschitz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℝ → E → E) (hSem : ∀ s x, ⟪x,f s x⟫_ℝ≤0) (hLip : ∀ s x y, ‖f s x-f s y‖≤0) :
    ∀ s x, f s x=0 := by
  intro s x
  have he (a b : E) : f s a=f s b := sub_eq_zero.mp (norm_le_zero_iff.mp (hLip s a b))
  have hn := hSem s (f s x)
  rw [he (f s x) x,real_inner_self_eq_norm_sq] at hn
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (f s x)])

theorem zero_field_step {n} (A : Tableau n) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t h : ℝ) (u : E) (f : ℝ → E → E) (hf : ∀ s x, f s x=0) : step A t h u f=u := by
  simp [step,RKUniform.slope,hf]

theorem uniform_auto_no_order_above_four {n} (A : Tableau n) (hr : RowSum A) (ρ : ℝ) (hρ : 0<ρ)
    (ho : SmoothClassicalOrder A 5) : ¬ UniformAuto A ρ := by
  intro hA
  apply no_uniform_method_of_classical_order_five A ρ hρ (smooth_order_five_implies_plane A ho)
  intro E _ _ _ t h L u f hh hL hcfl hSem hLip
  rcases eq_or_lt_of_le hh with he | hp
  · simp [← he,step]
  rcases eq_or_lt_of_le hL with he | hl
  · rw [zero_field_step A t h u f (semibounded_zero_state_lipschitz f hSem (by simpa [← he] using hLip))]
  exact (fixed_autonomous_iff_nonautonomous A hr (smooth_order_mono A (by decide : 2≤5) ho) h L hp hl).mp
    (hA h L hp hl hcfl) E t u f hSem hLip

theorem uniform_nonauto_no_order_above_four {n} (A : Tableau n) (ρ : ℝ) (hρ : 0<ρ)
    (ho : SmoothClassicalOrder A 5) : ¬ ActualUniform A ρ :=
  no_uniform_method_of_classical_order_five A ρ hρ (smooth_order_five_implies_plane A ho)

theorem one_autonomous_field_varying_starts {n} (A : Tableau n) (hr : RowSum A)
    (ho : SmoothClassicalOrder A 5) (ε : ℝ) (hε : 0<ε) :
    ∃ m : ℕ, let E := RKClockHistory.ClockHilbert (EuclideanSpace ℝ (Option (Fin m)))
      ∃ (f : RKClockHistory.ClockHilbert E → RKClockHistory.ClockHilbert E)
        (u : ℕ → RKClockHistory.ClockHilbert E) (uLimit : RKClockHistory.ClockHilbert E),
        ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ (∀ x, ⟪x,f x⟫_ℝ≤0) ∧
        (∀ x, ‖f x‖≤ε/2 ∧ ‖fderiv ℝ f x‖≤ε/2) ∧ (∀ k, ‖u k‖^2=3) ∧
        Tendsto u atTop (nhds uLimit) ∧ ∀ k, ‖u k‖<‖step A 0 ((1/2:ℝ)^k) (u k) (fun _ x=>f x)‖ := by
  obtain ⟨m,f,u,uL,hc,hcomp,hsem,hsmall,hu,hlim,hg⟩ := RKClockHistory.one_small_autonomous_field_with_varying_equal_norm_starts
    (clockTableau A) hr (smooth_order_five_clock_plane A ho) ε hε
  exact ⟨m,f,u,uL,hc,hcomp,hsem,hsmall,hu,hlim,fun k=>by rw [← clock_step_eq]; exact hg k⟩

end
end RKFullPaper
#print axioms RKFullPaper.fixed_autonomous_iff_nonautonomous
#print axioms RKFullPaper.uniform_auto_no_order_above_four
#print axioms RKFullPaper.one_autonomous_field_varying_starts
