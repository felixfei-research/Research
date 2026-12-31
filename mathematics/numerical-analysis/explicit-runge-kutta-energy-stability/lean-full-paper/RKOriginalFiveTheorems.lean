import RKPartACompleteLocal
import RKOriginalAutonomousArbitrary
import RKFixedDimensionFull
import RKTenComplexExactOrder
open Filter Set Metric
open scoped Topology BigOperators InnerProductSpace ContDiff NNReal Matrix
namespace RKFullPaper
open RKUniform
noncomputable section

/-- The actual ten-stage real-coefficient method is the same method in all five statements. -/
def OriginalPointwiseAutonomous : Prop := ∀ k : ℕ, 0<k →
  ∃ A : Tableau (1+(4*k+1)*(2*k)), RowSum A ∧ PointwiseAutonomous A ∧
    ActualOrderAtLeast A (2*k+1) ∧ SmoothClassicalExactOrder A (2*k+1)

def OriginalUniformAutonomous : Prop :=
  RowSum tenTableau ∧ SmoothClassicalExactOrder tenTableau 4 ∧ UniformAuto tenTableau (1/2048) ∧
  (∀ n (A : Tableau n), RowSum A → ∀ ρ : ℝ, 0<ρ → SmoothClassicalOrder A 5 → ¬UniformAuto A ρ) ∧
  (∀ n (A : Tableau n), RowSum A → SmoothClassicalOrder A 2 → ∀ h L : ℝ,0<h → 0<L →
    (FixedAuto A h L ↔ FixedNonauto A h L)) ∧
  (∀ n (A : Tableau n), RowSum A → SmoothClassicalOrder A 2 → ∀ h L : ℝ,0<h → 0<L →
    ∃ (m : ℕ) (_ : m≤n) (B : Tableau m), ReducedKeys B ∧ RowSum B ∧
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (t h : ℝ) (u : E) (f : ℝ→E→E), step B t h u f=step A t h u f) ∧
    (FixedAuto A h L ↔ CertificateExists B (h*L)) ∧
    (¬CertificateExists B (h*L) → let H := EuclideanSpace ℝ (Option (Fin m))
      ∃ f : RKClockHistory.ClockHilbert H → RKClockHistory.ClockHilbert H,
        ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ z,⟪z,f z⟫_ℝ≤0) ∧
        (∀ z w,‖f z-f w‖≤L*‖z-w‖) ∧ ∃ u,‖u‖<‖step A 0 h u (fun _ z=>f z)‖)) ∧
  (∀ n (A : Tableau n), RowSum A → SmoothClassicalOrder A 5 → ∀ ε : ℝ,0<ε →
    ∃ m : ℕ, let E := RKClockHistory.ClockHilbert (EuclideanSpace ℝ (Option (Fin m)))
      ∃ (f : RKClockHistory.ClockHilbert E → RKClockHistory.ClockHilbert E)
        (u : ℕ → RKClockHistory.ClockHilbert E) (uLimit : RKClockHistory.ClockHilbert E),
        ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ (∀ x,⟪x,f x⟫_ℝ≤0) ∧
        (∀ x,‖f x‖≤ε/2 ∧ ‖fderiv ℝ f x‖≤ε/2) ∧ (∀ k,‖u k‖^2=3) ∧
        Tendsto u atTop (nhds uLimit) ∧ ∀ k,‖u k‖<‖step A 0 ((1/2:ℝ)^k) (u k) (fun _ x=>f x)‖)

def OriginalFixedFieldObstruction : Prop :=
  (∀ n (A : Tableau n), SmoothClassicalOrder A 5 → ∀ L : ℝ≥0, 0<(L:ℝ) →
    let H := EuclideanSpace ℝ (Option (Fin n))
    ∃ (u : H) (f : ℝ×H→H) (h : ℕ→ℝ),
      ‖u‖=1 ∧ ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ LipschitzWith L f ∧
      (∀ t x,⟪x,f (t,x)⟫_ℝ≤0) ∧ f (0,u)=0 ∧
      (∀ k,0<h k) ∧ StrictAnti h ∧ Tendsto h atTop (𝓝 0) ∧
      ∀ k,‖u‖^2<‖step A 0 (h k) u (fun t x=>f (t,x))‖^2) ∧
  (∀ n (A : Tableau n) (ρ : ℝ),0<ρ → SmoothClassicalOrder A 5 → ¬ActualUniform A ρ) ∧
  ActualUniform tenTableau (1/2048) ∧ SmoothClassicalExactOrder tenTableau 4 ∧
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (t : ℝ) (u : E) (f : ℝ→E→E),
    ContDiffAt ℝ 1 (Function.uncurry f) (t,u) → (∀ s v,⟪v,f s v⟫_ℝ≤0) →
    ∃ δ : ℝ,0<δ ∧ ∀ h : ℝ,0<h → h≤δ → ‖step tenTableau t h u f‖≤‖u‖)

def OriginalExactCriterion : Prop := ∀ n (A : Tableau n) (ρ : ℝ),0<ρ →
  ∃ (m : ℕ) (_ : m≤n) (B : Tableau m), ReducedKeys B ∧
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (t h : ℝ) (u : E) (f : ℝ→E→E), step B t h u f=step A t h u f) ∧
    (ActualUniform A ρ ↔ CertificateExists B ρ) ∧
    (¬CertificateExists B ρ →
      ∃ f : ℝ × EuclideanSpace ℝ (Option (Fin m)) → EuclideanSpace ℝ (Option (Fin m)),
      ∃ u : EuclideanSpace ℝ (Option (Fin m)), ‖u‖=1 ∧ (∃ M : ℝ, ∀ x,‖f x‖≤M) ∧ ContDiff ℝ ∞ f ∧
      (∀ s x,⟪x,f (s,x)⟫_ℝ≤0) ∧ (∀ s x y,‖f (s,x)-f (s,y)‖≤ρ*‖x-y‖) ∧
      ‖u‖<‖step A 0 1 u (fun s x=>f (s,x))‖)

def OriginalFourthOrderAttainment : Prop :=
  RowSum tenTableau ∧ SmoothClassicalExactOrder tenTableau 4 ∧ ActualOrderAtLeast tenTableau 4 ∧
  ActualUniform tenTableau (1/2048) ∧ ComplexSmoothOrder tenTableau 4 ∧ ¬ComplexSmoothOrder tenTableau 5 ∧
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (t h L : ℝ) (u : H) (f : ℝ→H→H),
    0≤h → 0≤L → h*L≤1/2048 → (∀ t x,(⟪x,f t x⟫_ℂ).re≤0) →
    (∀ t x y,‖f t x-f t y‖≤L*‖x-y‖) →
    letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    ‖step tenTableau t h u f‖≤‖u‖) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (t h : ℝ) (u : E) (f : ℝ→E→E),
     (∀ s x,⟪x,f s x⟫_ℝ≤0) → (∀ s x y,‖f s x-f s y‖≤0) → step tenTableau t h u f=u) ∧
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : ℝ→H→H) (t : ℝ) (u : H), (∀ t x, (⟪x,f t x⟫_ℂ).re≤0) →
    letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    ContDiffAt ℝ 1 (Function.uncurry f) (t,u) → ∃ δ : ℝ,0<δ ∧ ∀ h,0<h → h≤δ → ‖step tenTableau t h u f‖≤‖u‖)

theorem original_pointwise_autonomous : OriginalPointwiseAutonomous := partA_full_original

theorem original_uniform_autonomous : OriginalUniformAutonomous := by
  refine ⟨RK10.abscissa_is_row_sum,ten_smooth_exact_four,?_,?_,?_,?_,?_⟩
  · intro h L hh hL hρ E _ _ _ u f hs hl
    exact ten_uniform_positive E 0 h L u (fun _ x=>f x) hh.le hL.le hρ (fun _=>hs) (fun _=>hl)
  · intro n A hr ρ hρ ho; exact uniform_auto_no_order_above_four A hr ρ hρ ho
  · intro n A hr ho h L hh hL; exact fixed_autonomous_iff_nonautonomous A hr ho h L hh hL
  · intro n A hr ho h L hh hL; exact arbitrary_auto_reduced_original A hr ho h L hh hL
  · intro n A hr ho ε hε; exact one_autonomous_field_varying_starts A hr ho ε hε

theorem original_fixed_field_obstruction : OriginalFixedFieldObstruction := by
  refine ⟨?_,?_,ten_uniform_positive,ten_smooth_exact_four,?_⟩
  · intro n A ho L hL; exact one_fixed_actual_field_original A ho L hL
  · intro n A ρ hρ ho; exact uniform_nonauto_no_order_above_four A ρ hρ ho
  · intro E _ _ t u f hf hs; exact ten_pointwise_nonautonomous t u f hf hs

theorem original_exact_criterion : OriginalExactCriterion := by
  intro n A ρ hρ; exact exact_original_certificate_all_tableaux A ρ hρ

theorem original_fourth_order_attainment : OriginalFourthOrderAttainment := by
  refine ⟨RK10.abscissa_is_row_sum,ten_smooth_exact_four,ten_order_four,ten_uniform_positive,
    ten_complex_exact_order_four.1,ten_complex_exact_order_four.2,?_,?_,?_⟩
  · intro H _ _ t h L u f hh hL hcfl hSem hLip; exact ten_complex_uniform_energy t h L u f hh hL hcfl hSem hLip
  · intro E _ _ t h u f hSem hLip; exact zero_field_step tenTableau t h u f (semibounded_zero_state_lipschitz f hSem hLip)
  · intro H _ _ f t u hSem; exact ten_complex_pointwise H f t u hSem

theorem exact_original_manuscript_all_five : OriginalPointwiseAutonomous ∧ OriginalUniformAutonomous ∧
    OriginalFixedFieldObstruction ∧ OriginalExactCriterion ∧ OriginalFourthOrderAttainment :=
  ⟨original_pointwise_autonomous,original_uniform_autonomous,original_fixed_field_obstruction,
    original_exact_criterion,original_fourth_order_attainment⟩

end
end RKFullPaper
#print axioms RKFullPaper.original_pointwise_autonomous
#print axioms RKFullPaper.original_uniform_autonomous
#print axioms RKFullPaper.original_fixed_field_obstruction
#print axioms RKFullPaper.original_exact_criterion
#print axioms RKFullPaper.original_fourth_order_attainment
#print axioms RKFullPaper.exact_original_manuscript_all_five
