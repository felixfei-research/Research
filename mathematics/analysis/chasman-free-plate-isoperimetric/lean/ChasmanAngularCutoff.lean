import ChasmanActualAngularWeakForm

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure MvPolynomial
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1500000

def plateAngularCutoffProfile (n:ℕ)(s:ℝ):ℝ:=
  Real.smoothTransition (((n:ℝ)+2)*(1-s)-1)

def plateAngularCutoff {d:ℕ}(n:ℕ)(x:Fin d→ℝ):ℝ:=
  plateAngularCutoffProfile n ((actualRadius x)^2)

lemma plate_cutoff_profile_smooth (n:ℕ):
    ContDiff ℝ 2 (plateAngularCutoffProfile n):=by
  unfold plateAngularCutoffProfile
  exact (Real.smoothTransition.contDiff (n:=2)).comp (by fun_prop)

lemma plate_radius_sq_smooth (d:ℕ):
    ContDiff ℝ 2 (fun x:Fin d→ℝ=>(actualRadius x)^2):=by
  simp_rw [←plate_poly_radius_eval]
  exact (plate_poly_eval_smooth _).of_le (by norm_num)

lemma plate_angular_cutoff_smooth {d:ℕ}(n:ℕ):
    ContDiff ℝ 2 (plateAngularCutoff (d:=d) n):=
  (plate_cutoff_profile_smooth n).comp (plate_radius_sq_smooth d)

lemma plate_angular_cutoff_range {d:ℕ}(n:ℕ)(x:Fin d→ℝ):
    0≤plateAngularCutoff n x∧plateAngularCutoff n x≤1:=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

def plateAngularCutoffK (d n:ℕ):Set (Fin d→ℝ):=
  {x|(actualRadius x)^2≤1-1/((n:ℝ)+2)}

lemma plate_angular_cutoffK_closed (d n:ℕ):IsClosed (plateAngularCutoffK d n):=
  isClosed_le (actual_radius_continuous.pow 2) continuous_const

lemma plate_angular_cutoffK_inside (d n:ℕ):plateAngularCutoffK d n⊆actualOriginBall d:=by
  intro x hx
  change (actualRadius x)^2≤1-1/((n:ℝ)+2) at hx
  rw [actual_originBall_eq_radiusBall]
  change actualRadius x<1
  have hp:0<1/((n:ℝ)+2):=by positivity
  by_contra! h
  nlinarith only [hx,h,hp,sq_nonneg (actualRadius x-1)]

lemma plate_angular_cutoffK_compact (d n:ℕ):IsCompact (plateAngularCutoffK d n):=
  (actual_originBall_bounded d).isCompact_closure.of_isClosed_subset (plate_angular_cutoffK_closed d n)
    ((plate_angular_cutoffK_inside d n).trans subset_closure)

lemma plate_angular_cutoff_support {d:ℕ}(n:ℕ):
    Function.support (plateAngularCutoff (d:=d) n)⊆plateAngularCutoffK d n:=by
  intro x hx
  by_contra! H
  have H':¬(actualRadius x)^2≤1-1/((n:ℝ)+2):=H
  have H:=lt_of_not_ge H'
  have E:((n:ℝ)+2)*(1-(actualRadius x)^2)-1≤0:=by
    have h1:1-(actualRadius x)^2≤1/((n:ℝ)+2):=by linarith only [H]
    have h2:((n:ℝ)+2)*(1-(actualRadius x)^2)≤1:=by simpa only [mul_comm] using (le_div_iff₀ (by positivity:(0:ℝ)<(n:ℝ)+2)).mp h1
    linarith
  exact hx (Real.smoothTransition.zero_of_nonpos E)

lemma plate_angular_cutoff_compact {d:ℕ}(n:ℕ):HasCompactSupport (plateAngularCutoff (d:=d) n):=
  HasCompactSupport.of_support_subset_isCompact (plate_angular_cutoffK_compact d n) (plate_angular_cutoff_support n)
lemma plate_angular_cutoff_tsupport {d:ℕ}(n:ℕ):
    tsupport (plateAngularCutoff (d:=d) n)⊆actualOriginBall d:=
  (closure_minimal (plate_angular_cutoff_support n) (plate_angular_cutoffK_closed d n)).trans (plate_angular_cutoffK_inside d n)

lemma plate_angular_cutoff_eventually_one {d:ℕ}(x:Fin d→ℝ)(hx:x∈actualOriginBall d):
    ∀ᶠn:ℕ in atTop,plateAngularCutoff n x=1:=by
  rw [actual_originBall_eq_radiusBall] at hx
  have hr:actualRadius x<1:=hx
  have hs:0<1-(actualRadius x)^2:=by nlinarith [actual_radius_nonneg x]
  obtain ⟨N,hN⟩:=exists_nat_gt (2/(1-(actualRadius x)^2))
  refine eventually_atTop.2 ⟨N,?_⟩
  intro n hn
  have H:(N:ℝ)≤(n:ℝ):=by exact_mod_cast hn
  have hbound:2/(1-(actualRadius x)^2)≤(n:ℝ)+2:=by linarith only [H,hN]
  have hM:= (div_le_iff₀ hs).mp hbound
  unfold plateAngularCutoff plateAngularCutoffProfile
  apply Real.smoothTransition.one_of_one_le
  linarith only [hM]

lemma plate_cutoff_partial {d:ℕ}(n:ℕ)(j:Fin d)(x:Fin d→ℝ):
    platePartial (plateAngularCutoff n) j x=
      deriv (plateAngularCutoffProfile n) ((actualRadius x)^2)*(2*x j):=by
  have hF:HasDerivAt (plateAngularCutoffProfile n) (deriv (plateAngularCutoffProfile n) ((actualRadius x)^2))
      ((actualRadius x)^2):=
    (((plate_cutoff_profile_smooth n).differentiable (by norm_num)) _).hasDerivAt
  have hC:HasDerivAt (fun t:ℝ=> (actualRadius (actualRadialCoordinate x j t))^2) (2*x j) 0:=by
    simp_rw [actual_radius_sq]
    exact actual_radius_sq_coordinate_deriv x j
  have E:HasDerivAt (plateAngularCutoffProfile n) (deriv (plateAngularCutoffProfile n) ((actualRadius x)^2))
      ((actualRadius (actualRadialCoordinate x j 0))^2):=by rw [actual_radial_coordinate_zero];exact hF
  have H:=E.comp 0 hC
  exact (plate_partial_line_derivative ((plate_angular_cutoff_smooth n).differentiable (by norm_num)) x j).unique H

def plateAngularProbe {d:ℕ}(n:ℕ)(p:PlatePoly d)(x:Fin d→ℝ):ℝ:=
  plateAngularCutoff n x*eval x p

lemma plate_angular_probe_smooth {d:ℕ}(n:ℕ)(p:PlatePoly d):
    ContDiff ℝ 2 (plateAngularProbe n p):=
  (plate_angular_cutoff_smooth n).mul ((plate_poly_eval_smooth p).of_le (by norm_num))

lemma plate_angular_probe_compact {d:ℕ}(n:ℕ)(p:PlatePoly d):
    HasCompactSupport (plateAngularProbe n p):=(plate_angular_cutoff_compact (d:=d) n).mul_right

lemma plate_angular_probe_tsupport {d:ℕ}(n:ℕ)(p:PlatePoly d):
    tsupport (plateAngularProbe n p)⊆actualOriginBall d:=
  tsupport_mul_subset_left.trans (plate_angular_cutoff_tsupport n)

/-- Smooth radial cutoffs commute exactly with angular differentiation
on physical coordinate polynomials, with no boundary assumption. -/
theorem plate_angular_probe_rotation {d:ℕ}(n:ℕ)(p:PlatePoly d)(i j:Fin d)(x:Fin d→ℝ):
    plateAngularTest (plateAngularProbe n p) i j x=plateAngularProbe n (platePolyRot p i j) x:=by
  unfold plateAngularTest plateAngularProbe platePolyRot
  rw [plate_partial_product ((plate_angular_cutoff_smooth n).differentiable (by norm_num)) ((plate_poly_eval_smooth p).differentiable (by norm_num)),
    plate_partial_product ((plate_angular_cutoff_smooth n).differentiable (by norm_num)) ((plate_poly_eval_smooth p).differentiable (by norm_num)),
    plate_cutoff_partial,plate_cutoff_partial,plate_poly_eval_partial,plate_poly_eval_partial]
  simp only [map_sub,map_mul,eval_X]
  ring

#print axioms plate_angular_cutoff_tsupport
#print axioms plate_angular_cutoff_eventually_one
#print axioms plate_angular_probe_rotation
end
end ChasmanFreePlate
