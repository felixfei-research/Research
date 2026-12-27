import ChasmanPolynomialAngularSpectrum

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1500000

lemma plate_partial_line_derivative {d:ℕ}{φ:(Fin d→ℝ)→ℝ}(hφ:Differentiable ℝ φ)(x:Fin d→ℝ)(j:Fin d):
    HasDerivAt (fun t:ℝ=>φ (actualRadialCoordinate x j t)) (platePartial φ j x) 0:=by
  have hF:HasFDerivAt φ (fderiv ℝ φ x) (actualRadialCoordinate x j 0):=by
    rw [actual_radial_coordinate_zero];exact (hφ x).hasFDerivAt
  have hC:HasDerivAt (fun t:ℝ=>actualRadialCoordinate x j t) (fun i=>actualDelta i j) 0:=
    (hasDerivAt_pi).2 (fun i=>actual_coordinate_deriv x i j)
  exact hF.comp_hasDerivAt 0 hC

lemma plate_partial_product {d:ℕ}{f g:(Fin d→ℝ)→ℝ}
    (hf:Differentiable ℝ f)(hg:Differentiable ℝ g)(j:Fin d)(x:Fin d→ℝ):
    platePartial (fun x=>f x*g x) j x=platePartial f j x*g x+f x*platePartial g j x:=by
  have H:HasDerivAt (fun t=>f (actualRadialCoordinate x j t)*g (actualRadialCoordinate x j t))
    (platePartial f j x*g x+f x*platePartial g j x) 0:=by
    simpa only [actual_radial_coordinate_zero] using
      (plate_partial_line_derivative hf x j).mul (plate_partial_line_derivative hg x j)
  exact (plate_partial_line_derivative (hf.mul hg) x j).unique H

lemma plate_partial_coordinate {d:ℕ}(i j:Fin d)(x:Fin d→ℝ):
    platePartial (fun y=>y i) j x=actualDelta i j:=
  (plate_partial_line_derivative (differentiable_apply i) x j).unique (actual_coordinate_deriv x i j)

lemma plate_partial_coord_mul {d:ℕ}{φ:(Fin d→ℝ)→ℝ}(hφ:ContDiff ℝ 1 φ)(i j:Fin d)(x:Fin d→ℝ):
    platePartial (fun y=>y i*φ y) j x=actualDelta i j*φ x+x i*platePartial φ j x:=by
  rw [plate_partial_product (differentiable_apply i) (hφ.differentiable (by norm_num)),plate_partial_coordinate]

lemma plate_test_partial_memLp {d:ℕ}{φ:(Fin d→ℝ)→ℝ}(hφ:ContDiff ℝ 1 φ)(j:Fin d):
    MemLp (platePartial φ j) 2 (volume.restrict (actualOriginBall d)):=by
  rw [actual_originBall_eq_radiusBall]
  exact plate_memLp_continuous_radiusBall ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)

lemma plate_test_function_memLp {d:ℕ}{φ:(Fin d→ℝ)→ℝ}(hφ:ContDiff ℝ 1 φ):
    MemLp φ 2 (volume.restrict (actualOriginBall d)):=by
  rw [actual_originBall_eq_radiusBall]
  exact plate_memLp_continuous_radiusBall hφ.continuous

def plateAngularTest {d:ℕ}(φ:(Fin d→ℝ)→ℝ)(i j:Fin d)(x:Fin d→ℝ):ℝ:=
  x i*platePartial φ j x-x j*platePartial φ i x

/-- Literal rotation-valued weak integration by parts, derived from the
given ordinary coordinate distributional graph. The two divergence
terms cancel exactly, including i=j. -/
theorem plate_actual_angular_weak_ibp {d:ℕ}
    {F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}
    (hF:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (hG:∀j,MemLp (G j) 2 (volume.restrict (actualOriginBall d)))
    (hW:∀j,PlateWeakPartialOn (actualOriginBall d) j F (G j))
    (φ:(Fin d→ℝ)→ℝ)(hφ:ContDiff ℝ 1 φ)(hS:HasCompactSupport φ)(hSub:tsupport φ⊆actualOriginBall d)
    (i j:Fin d):
    plateBallPair (plateAngularField G i j) φ= -plateBallPair F (plateAngularTest φ i j):=by
  let μ:=volume.restrict (actualOriginBall d)
  let a(x:Fin d→ℝ):ℝ:=x i*φ x
  let b(x:Fin d→ℝ):ℝ:=x j*φ x
  have ha:ContDiff ℝ 1 a:=(contDiff_apply ℝ ℝ i).mul hφ
  have hb:ContDiff ℝ 1 b:=(contDiff_apply ℝ ℝ j).mul hφ
  have haS:HasCompactSupport a:=hS.mul_left
  have hbS:HasCompactSupport b:=hS.mul_left
  have haSub:tsupport a⊆actualOriginBall d:=tsupport_mul_subset_right.trans hSub
  have hbSub:tsupport b⊆actualOriginBall d:=tsupport_mul_subset_right.trans hSub
  have HA:=hW j a ha haS haSub
  have HB:=hW i b hb hbS hbSub
  have hIa:Integrable (fun x=>F x*platePartial a j x) μ:=hF.integrable_mul (plate_test_partial_memLp ha j)
  have hIb:Integrable (fun x=>F x*platePartial b i x) μ:=hF.integrable_mul (plate_test_partial_memLp hb i)
  have hGa:Integrable (fun x=>G j x*a x) μ:=(hG j).integrable_mul (plate_test_function_memLp ha)
  have hGb:Integrable (fun x=>G i x*b x) μ:=(hG i).integrable_mul (plate_test_function_memLp hb)
  have HF:plateBallPair F (plateAngularTest φ i j)=
    (∫x,F x*platePartial a j x ∂μ)-(∫x,F x*platePartial b i x ∂μ):=by
    unfold plateBallPair
    rw [←integral_sub hIa hIb]
    apply integral_congr_ae
    refine Eventually.of_forall (fun x=>?_)
    change F x*plateAngularTest φ i j x=F x*platePartial a j x-F x*platePartial b i x
    unfold a b plateAngularTest
    rw [plate_partial_coord_mul hφ i j x,plate_partial_coord_mul hφ j i x]
    have hd:actualDelta i j=actualDelta j i:=by
      by_cases h:i=j
      · subst j;simp [actualDelta]
      · simp [actualDelta,h,Ne.symm h]
    rw [hd];ring
  have HG:plateBallPair (plateAngularField G i j) φ=
    (∫x,G j x*a x ∂μ)-(∫x,G i x*b x ∂μ):=by
    unfold plateBallPair
    rw [←integral_sub hGa hGb]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x=>by unfold plateAngularField a b;ring)
  rw [HF,HG]
  linarith only [HA,HB]

#print axioms plate_partial_product
#print axioms plate_actual_angular_weak_ibp
end
end ChasmanFreePlate
