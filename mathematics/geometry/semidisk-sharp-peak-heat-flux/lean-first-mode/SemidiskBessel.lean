import SmoothParametric

noncomputable section
namespace SemidiskModel
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
open VirasoroDistance (turn integral_circle_contDiff integral_firstPartial_hasDerivAt firstPartial)

def j1 (r : ℝ) := (∫ θ in (0:ℝ)..turn, Real.sin (r * Real.cos θ) * Real.cos θ) / turn
def j0 (r : ℝ) := (∫ θ in (0:ℝ)..turn, Real.cos (r * Real.cos θ)) / turn
def j1p (r : ℝ) := (∫ θ in (0:ℝ)..turn, Real.cos (r * Real.cos θ) * (Real.cos θ)^2) / turn
def j1pp (r : ℝ) := (∫ θ in (0:ℝ)..turn, -Real.sin (r * Real.cos θ) * (Real.cos θ)^3) / turn

private def C (q : ℝ × ℝ) := Real.cos q.2
private def R (q : ℝ × ℝ) := q.1 * C q

private theorem c_smooth : ContDiff ℝ ∞ C := Real.contDiff_cos.comp contDiff_snd
private theorem r_smooth : ContDiff ℝ ∞ R := contDiff_fst.mul c_smooth
private theorem s_smooth : ContDiff ℝ ∞ (fun q => Real.sin (R q)) := Real.contDiff_sin.comp r_smooth
private theorem cc_smooth : ContDiff ℝ ∞ (fun q => Real.cos (R q)) := Real.contDiff_cos.comp r_smooth

theorem j1_smooth : ContDiff ℝ ∞ j1 :=
  (integral_circle_contDiff (s_smooth.mul c_smooth)).div_const _

theorem j0_smooth : ContDiff ℝ ∞ j0 :=
  (integral_circle_contDiff cc_smooth).div_const _

private theorem partial_eq {F : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ F)
    {D : ℝ × ℝ → ℝ} (hD : ∀ r θ, HasDerivAt (fun t => F (t,θ)) (D (r,θ)) r) :
    firstPartial F = D := by
  funext q
  exact (VirasoroDistance.firstPartial_hasDerivAt h q.1 q.2).unique (hD q.1 q.2)

theorem j1_hasDeriv (r : ℝ) : HasDerivAt j1 (j1p r) r := by
  let F (q : ℝ × ℝ) := Real.sin (R q) * C q
  have hF : ContDiff ℝ ∞ F := s_smooth.mul c_smooth
  have H := (integral_firstPartial_hasDerivAt hF r).div_const turn
  have E : firstPartial F = fun q => Real.cos (R q) * (C q)^2 := by
    apply partial_eq hF
    intro t θ
    convert (((hasDerivAt_id t).mul_const (Real.cos θ)).sin.mul_const (Real.cos θ)) using 1
    simp only [R,C,id_eq]
    rw [mul_comm t (Real.cos θ)]
    ring
  rw [E] at H
  exact H

theorem j1p_hasDeriv (r : ℝ) : HasDerivAt j1p (j1pp r) r := by
  let F (q : ℝ × ℝ) := Real.cos (R q) * (C q)^2
  have hF : ContDiff ℝ ∞ F := cc_smooth.mul (c_smooth.pow 2)
  have H := (integral_firstPartial_hasDerivAt hF r).div_const turn
  have E : firstPartial F = fun q => -Real.sin (R q) * (C q)^3 := by
    apply partial_eq hF
    intro t θ
    convert (((hasDerivAt_id t).mul_const (Real.cos θ)).cos.mul_const ((Real.cos θ)^2)) using 1
    simp only [R,C,id_eq]
    rw [mul_comm t (Real.cos θ)]
    ring
  rw [E] at H
  exact H

theorem j1_zero : j1 0 = 0 := by simp [j1]

theorem integral_cos_sq : ∫ θ in (0:ℝ)..turn, (Real.cos θ)^2 = turn/2 := by
  have E : ∀ θ : ℝ, (Real.cos θ)^2 = (1 + Real.cos (2*θ))/2 := by
    intro θ
    rw [Real.cos_two_mul]
    ring
  simp_rw [E]
  have CH : Continuous (fun t : ℝ => Real.cos (2*t)) := by fun_prop
  have U : ∫ θ in (0:ℝ)..turn, Real.cos (2*θ) = 0 := by
    have E (θ : ℝ) : HasDerivAt (fun t => Real.sin (2*t)/2) (Real.cos (2*θ)) θ := by
      convert (((hasDerivAt_id θ).const_mul (2:ℝ)).sin.div_const (2:ℝ)) using 1 <;> simp [id_eq] <;> ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => E t)
      (CH.intervalIntegrable _ _)]
    unfold turn
    have T : (2:ℝ)*(2*Real.pi) = (4:ℕ)*Real.pi := by norm_num; ring
    rw [T, Real.sin_nat_mul_pi]
    simp
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (CH.intervalIntegrable _ _), U]
  simp

theorem j1p_zero : j1p 0 = 1/2 := by
  unfold j1p
  simp only [zero_mul, Real.cos_zero, one_mul]
  rw [integral_cos_sq]
  have h : 0 < turn := by unfold turn; positivity
  field_simp

#print axioms j1_hasDeriv
#print axioms j1p_zero

private theorem int_circle_deriv_zero (F D : ℝ → ℝ)
    (hD : Continuous D) (h : ∀ t, HasDerivAt F (D t) t) (hP : F turn = F 0) :
    (∫ t in (0:ℝ)..turn, D t) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    (hD.intervalIntegrable _ _), hP, sub_self]

private theorem trig_relation_one (r : ℝ) :
    (∫ t in (0:ℝ)..turn, Real.cos t * Real.sin (r*Real.cos t)
      - r*(Real.sin t)^2*Real.cos (r*Real.cos t)) = 0 := by
  apply int_circle_deriv_zero (fun t => Real.sin t * Real.sin (r*Real.cos t))
  · fun_prop
  · intro t
    convert (Real.hasDerivAt_sin t).mul (((Real.hasDerivAt_cos t).const_mul r).sin) using 1
    ring
  · unfold turn
    simp [Real.sin_two_pi]

private theorem trig_relation_two (r : ℝ) :
    (∫ t in (0:ℝ)..turn,
      ((Real.cos t)^2-(Real.sin t)^2)*Real.cos (r*Real.cos t) +
        r*(Real.sin t)^2*Real.cos t*Real.sin (r*Real.cos t)) = 0 := by
  apply int_circle_deriv_zero (fun t => Real.sin t * Real.cos t * Real.cos (r*Real.cos t))
  · fun_prop
  · intro t
    convert ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).mul
      (((Real.hasDerivAt_cos t).const_mul r).cos) using 1
    simp only [Pi.mul_apply]
    ring
  · unfold turn
    simp [Real.sin_two_pi]

theorem j1_ode (r : ℝ) : r^2*j1pp r + r*j1p r + (r^2-1)*j1 r = 0 := by
  let A (t : ℝ) := Real.sin (r*Real.cos t)*Real.cos t
  let B (t : ℝ) := Real.cos (r*Real.cos t)*(Real.cos t)^2
  let D (t : ℝ) := -Real.sin (r*Real.cos t)*(Real.cos t)^3
  let S (t : ℝ) := Real.sin t^2 * Real.cos (r*Real.cos t)
  let P (t : ℝ) := (Real.sin t)^2*Real.cos t*Real.sin (r*Real.cos t)
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hB : Continuous B := by dsimp [B]; fun_prop
  have hD : Continuous D := by dsimp [D]; fun_prop
  have hS : Continuous S := by dsimp [S]; fun_prop
  have hP : Continuous P := by dsimp [P]; fun_prop
  have ES : ∀ t, -Real.sin (r*Real.cos t)*(Real.cos t)^3 + Real.sin (r*Real.cos t)*Real.cos t = P t := by
    intro t
    unfold P
    rw [show (Real.sin t)^2 = 1-(Real.cos t)^2 by linarith [Real.sin_sq_add_cos_sq t]]
    ring
  have K : (∫ t in (0:ℝ)..turn, D t) + (∫ t in (0:ℝ)..turn, A t) = ∫ t in (0:ℝ)..turn, P t := by
    rw [← intervalIntegral.integral_add (hD.intervalIntegrable _ _) (hA.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr (fun t _ => ES t)
  have L₁ := trig_relation_one r
  have L₂ := trig_relation_two r
  have LT₁ : (∫ t in (0:ℝ)..turn, A t - r*S t) = 0 := by
    convert L₁ using 1
    apply intervalIntegral.integral_congr
    intro t _
    unfold A S
    ring
  have LT₂ : (∫ t in (0:ℝ)..turn, (B t-S t) + r*P t) = 0 := by
    convert L₂ using 1
    apply intervalIntegral.integral_congr
    intro t _
    unfold B S P
    ring
  have hSm : Continuous (fun t => r*S t) := continuous_const.mul hS
  have hPm : Continuous (fun t => r*P t) := continuous_const.mul hP
  rw [intervalIntegral.integral_sub (hA.intervalIntegrable _ _) (hSm.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at LT₁
  rw [intervalIntegral.integral_add ((hB.sub hS).intervalIntegrable _ _) (hPm.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hB.intervalIntegrable _ _) (hS.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at LT₂
  change r^2*((∫ t in (0:ℝ)..turn, D t)/turn) + r*((∫ t in (0:ℝ)..turn, B t)/turn) +
    (r^2-1)*((∫ t in (0:ℝ)..turn, A t)/turn) = 0
  have hturn : turn ≠ 0 := by unfold turn; positivity
  field_simp
  linear_combination r^2*K + r*LT₂ - LT₁

#print axioms j1_ode

theorem j1p_abs_le_half (r : ℝ) : |j1p r| ≤ 1/2 := by
  have ht : 0 < turn := by unfold turn; positivity
  let F (x : ℝ) := Real.cos (r*Real.cos x) * (Real.cos x)^2
  let G (x : ℝ) := (Real.cos x)^2
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hG : Continuous G := by dsimp [G]; fun_prop
  change |(∫ x in (0:ℝ)..turn, F x)/turn| ≤ 1/2
  rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]
  refine (intervalIntegral.norm_integral_le_integral_norm (f := F) ht.le).trans ?_
  calc
    (∫ x in (0:ℝ)..turn, ‖F x‖) ≤ ∫ x in (0:ℝ)..turn, G x := by
      apply intervalIntegral.integral_mono_on ht.le (hF.norm.intervalIntegrable _ _) (hG.intervalIntegrable _ _)
      intro x _
      simp only [Real.norm_eq_abs,F,G,abs_mul,abs_of_nonneg (sq_nonneg (Real.cos x))]
      exact mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)
    _ = 1/2*turn := by rw [integral_cos_sq]; ring

theorem j1_abs_le_half_mul {r : ℝ} (hr : 0 ≤ r) : |j1 r| ≤ r/2 := by
  have CP : Continuous j1p := continuous_iff_continuousAt.mpr (fun t => (j1p_hasDeriv t).continuousAt)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => j1_hasDeriv t)
    (CP.intervalIntegrable (μ := volume) 0 r)
  rw [j1_zero,sub_zero] at H
  rw [← H,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hr).trans ?_
  calc (∫ t in (0:ℝ)..r, ‖j1p t‖) ≤ ∫ _ in (0:ℝ)..r, (1/2:ℝ) := by
        apply intervalIntegral.integral_mono_on hr
          (CP.norm.intervalIntegrable _ _) intervalIntegrable_const
        intro x _
        exact j1p_abs_le_half x
    _ = r/2 := by simp; ring

theorem j1j0_relation (r : ℝ) : r*j1p r+j1 r=r*j0 r := by
  let A (t : ℝ) := Real.sin (r*Real.cos t)*Real.cos t
  let B (t : ℝ) := Real.cos (r*Real.cos t)*(Real.cos t)^2
  let S (t : ℝ) := (Real.sin t)^2*Real.cos (r*Real.cos t)
  let T (t : ℝ) := Real.cos (r*Real.cos t)
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hB : Continuous B := by dsimp [B]; fun_prop
  have hS : Continuous S := by dsimp [S]; fun_prop
  have hSm : Continuous (fun t => r*S t) := continuous_const.mul hS
  have L : (∫ t in (0:ℝ)..turn, A t - r*S t) = 0 := by
    convert trig_relation_one r using 1
    apply intervalIntegral.integral_congr
    intro t _
    unfold A S
    ring
  rw [intervalIntegral.integral_sub (hA.intervalIntegrable _ _) (hSm.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at L
  have K : (∫ t in (0:ℝ)..turn, B t) + (∫ t in (0:ℝ)..turn, S t) = ∫ t in (0:ℝ)..turn, T t := by
    rw [← intervalIntegral.integral_add (hB.intervalIntegrable _ _) (hS.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t _
    unfold B S T
    dsimp only
    rw [mul_comm (Real.cos (r*Real.cos t)) _, ← add_mul,add_comm ((Real.cos t)^2),Real.sin_sq_add_cos_sq,one_mul]
  change r*((∫ t in (0:ℝ)..turn, B t)/turn) + ((∫ t in (0:ℝ)..turn, A t)/turn) =
    r*((∫ t in (0:ℝ)..turn, T t)/turn)
  have hturn : turn ≠ 0 := by unfold turn; positivity
  field_simp
  linear_combination L + r*K

#print axioms j1p_abs_le_half
#print axioms j1j0_relation
