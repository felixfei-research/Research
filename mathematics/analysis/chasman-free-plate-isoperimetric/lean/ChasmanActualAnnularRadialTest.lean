import ChasmanActualRadialFactorODE

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 700000

def plateAnnularTest {d:ℕ}(h:ℝ→ℝ)(i:Fin d)(x:Fin d→ℝ):ℝ:=actualRadialTrial h x i

def plateAnnularOperator (d:ℕ)(h:ℝ→ℝ)(r:ℝ):ℝ:=
  deriv (deriv h) r+((d:ℝ)-1)*(deriv h r/r-h r/r^2)

lemma plate_radius_smooth_at_positive {d:ℕ}{x:Fin d→ℝ}(hx:0<actualRadius x):
    ContDiffAt ℝ plateSmoothOrder actualRadius x:=by
  have H:ContDiff ℝ plateSmoothOrder (fun y:Fin d→ℝ=>∑j,(y j)^2):=by
    apply ContDiff.sum
    intro j hj
    exact (contDiff_apply ℝ ℝ j).pow 2
  have E:(∑j,(x j)^2)≠0:=by rw [←actual_radius_sq];positivity
  exact H.contDiffAt.sqrt E

lemma plate_annular_test_smooth {d:ℕ}{h:ℝ→ℝ}(hh:ContDiff ℝ plateSmoothOrder h)
    (hc:tsupport h⊆Ioo (0:ℝ) 1)(i:Fin d):ContDiff ℝ plateSmoothOrder (plateAnnularTest h i):=by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:0<actualRadius x
  · have hr:=plate_radius_smooth_at_positive hx
    exact ((hh.contDiffAt.comp x hr).mul ((contDiff_apply ℝ ℝ i).contDiffAt.div hr hx.ne'))
  · have h0:actualRadius x=0:=le_antisymm (le_of_not_gt hx) (actual_radius_nonneg x)
    have E:actualRadius x∈(tsupport h)ᶜ:=by
      intro H
      have :=(hc H).1
      linarith
    have N:∀ᶠy in 𝓝 x,actualRadius y∈(tsupport h)ᶜ:=
      ((actual_radius_continuous (d:=d)).tendsto x) ((isClosed_closure.isOpen_compl).eventually_mem E)
    apply (contDiffAt_const (c:=0)).congr_of_eventuallyEq
    filter_upwards [N] with y hy
    have Z:h (actualRadius y)=0:=by
      by_contra H
      exact hy (subset_tsupport _ H)
    simp [plateAnnularTest,actualRadialTrial,Z]

lemma plate_annular_test_support {d:ℕ}{h:ℝ→ℝ}(hc:tsupport h⊆Ioo (0:ℝ) 1)
    (i:Fin d):∃K:Set (Fin d→ℝ),IsCompact K∧K⊆actualOriginBall d∧tsupport (plateAnnularTest h i)⊆K:=by
  let K:Set (Fin d→ℝ):=actualRadius ⁻¹' tsupport h
  have hKc:IsClosed K:=isClosed_closure.preimage actual_radius_continuous
  have hKB:K⊆actualOriginBall d:=by
    intro x hx
    rw [actual_originBall_eq_radiusBall]
    exact (hc hx).2
  have hK:IsCompact K:=(actual_originBall_bounded d).isCompact_closure.of_isClosed_subset hKc (hKB.trans subset_closure)
  refine ⟨K,hK,hKB,closure_minimal ?_ hKc⟩
  intro x hx
  change actualRadius x∈tsupport h
  apply subset_tsupport
  by_contra H
  exact hx (by simp [plateAnnularTest,actualRadialTrial,not_not.mp H])

def plateMakeAnnularTest {d:ℕ}{h:ℝ→ℝ}(hh:ContDiff ℝ plateSmoothOrder h)
    (hc:tsupport h⊆Ioo (0:ℝ) 1)(i:Fin d):PlateCompactTest d where
  f:=plateAnnularTest h i
  smooth:=plate_annular_test_smooth hh hc i
  compact:=by
    obtain ⟨K,hK,_,hSub⟩:=plate_annular_test_support hc i
    exact HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport _).trans hSub)
  inside:=by
    obtain ⟨K,_,hKB,hSub⟩:=plate_annular_test_support hc i
    exact hSub.trans hKB

lemma plate_annular_partial {d:ℕ}{h:ℝ→ℝ}(hh:ContDiff ℝ plateSmoothOrder h)
    (hc:tsupport h⊆Ioo (0:ℝ) 1)(i j:Fin d)(x:Fin d→ℝ)(hx:0<actualRadius x):
    platePartial (plateAnnularTest h i) j x=actualTrialGradient h (deriv h) x i j:=
  (plate_partial_line_derivative ((plate_annular_test_smooth hh hc i).differentiable plate_smooth_order_one) x j).unique
    (actual_trial_first_derivative h (deriv h) x i j hx ((hh.differentiable plate_smooth_order_one) _).hasDerivAt)

lemma plate_annular_second_partial {d:ℕ}{h:ℝ→ℝ}(hh:ContDiff ℝ plateSmoothOrder h)
    (hc:tsupport h⊆Ioo (0:ℝ) 1)(i j k:Fin d)(x:Fin d→ℝ)(hx:0<actualRadius x):
    platePartial (platePartial (plateAnnularTest h i) j) k x=
      actualTrialHessian h (deriv h) (deriv (deriv h)) x i j k:=by
  have H:=actual_trial_second_derivative h (deriv h) (deriv (deriv h)) x i j k hx
    ((hh.differentiable plate_smooth_order_one) _).hasDerivAt
    (((plate_smooth_deriv hh).differentiable plate_smooth_order_one) _).hasDerivAt
  have hC:Continuous (fun t:ℝ=>actualRadius (actualRadialCoordinate x k t)):=
    actual_radius_continuous.comp (continuous_pi (fun _=>by unfold actualRadialCoordinate;fun_prop))
  have hN:∀ᶠt:ℝ in 𝓝 0,0<actualRadius (actualRadialCoordinate x k t):=
    (hC.tendsto 0) (Ioi_mem_nhds (by rw [actual_radial_coordinate_zero];exact hx))
  have H2:HasDerivAt (fun t:ℝ=>platePartial (plateAnnularTest h i) j (actualRadialCoordinate x k t))
    (actualTrialHessian h (deriv h) (deriv (deriv h)) x i j k) 0:=by
    apply H.congr_of_eventuallyEq
    filter_upwards [hN] with t ht
    exact plate_annular_partial hh hc i j _ ht
  exact (plate_partial_line_derivative ((plate_partial_smooth (plate_annular_test_smooth hh hc i) j).differentiable
    plate_smooth_order_one) x k).unique H2

/-- Exact classical Laplacian of arbitrary compact annular degree-one
test functions. The profile itself need not be a Bessel function. -/
theorem plate_actual_annular_laplace {d:ℕ}{h:ℝ→ℝ}
    (hh:ContDiff ℝ plateSmoothOrder h)(hc:tsupport h⊆Ioo (0:ℝ) 1)(i:Fin d)(x:Fin d→ℝ)
    (hx:0<actualRadius x):
    plateLaplace (plateAnnularTest h i) x=plateAnnularOperator d h (actualRadius x)*actualUnit x i:=by
  unfold plateLaplace
  simp_rw [plate_annular_second_partial hh hc i _ _ x hx]
  rw [actual_trial_laplacian h (deriv h) (deriv (deriv h)) x hx i]
  unfold plateAnnularOperator actualTrialQ
  field_simp [hx.ne']
  <;> ring

#print axioms plate_annular_test_smooth
#print axioms plate_annular_test_support
#print axioms plate_actual_annular_laplace
end
end ChasmanFreePlate
