import ChasmanOrthogonalReflection

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Matrix
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1200000

def plateRadialAxis {d:ℕ}(i:Fin d)(r:ℝ):Fin d→ℝ:=fun j=>if j=i then r else 0
lemma plate_axis_continuous {d:ℕ}(i:Fin d):Continuous (plateRadialAxis i):=by
  apply continuous_pi
  intro j
  by_cases h:j=i
  · simpa [plateRadialAxis,h] using (continuous_id:Continuous (fun r:ℝ=>r))
  · simpa [plateRadialAxis,h] using (continuous_const:Continuous (fun _:ℝ=>(0:ℝ)))

lemma plate_axis_radius {d:ℕ}(i:Fin d)(r:ℝ)(hr:0≤r):
    actualRadius (plateRadialAxis i r)=r:=by
  apply (sq_eq_sq₀ (actual_radius_nonneg _) hr).mp
  rw [actual_radius_sq]
  simp only [plateRadialAxis,ite_pow,zero_pow (by decide: (2:ℕ)≠0)]
  rw [Finset.sum_ite_eq' Finset.univ i (fun _=>r^2)]
  simp

lemma plate_haar_unweighted_invariant {d:ℕ}(S:PlateOG d)(F:(Fin d→ℝ)→ℝ)(x:Fin d→ℝ):
    plateHaarAvgF (fun _=>1) F (plateOrthoEquiv S x)=plateHaarAvgF (fun _=>1) F x:=by
  let ν:=plateOGHaar d
  unfold plateHaarAvgF plateProbabilityAverage plateHaarRotF plateRotFun
  simp only [one_mul]
  have E:= (measurePreserving_mul_left ν S).integral_comp (MeasurableEquiv.mulLeft S).measurableEmbedding
    (fun R=>F (plateOrthoEquiv R⁻¹ (plateOrthoEquiv S x)))
  change (∫R,F (plateOrthoEquiv (S*R)⁻¹ (plateOrthoEquiv S x)) ∂ν)=
    ∫R,F (plateOrthoEquiv R⁻¹ (plateOrthoEquiv S x)) ∂ν at E
  rw [←E]
  apply integral_congr_ae
  refine Eventually.of_forall (fun R=>?_)
  change F (plateOrthoEquiv (S*R)⁻¹ (plateOrthoEquiv S x))=F (plateOrthoEquiv R⁻¹ x)
  rw [_root_.mul_inv_rev,plate_ortho_apply_mul R⁻¹ S⁻¹,←plate_ortho_apply_mul S⁻¹ S,inv_mul_cancel]
  have hI:plateOrthoEquiv (1:PlateOG d) x=x:=by change (1:Matrix (Fin d) (Fin d) ℝ)*ᵥx=x;exact Matrix.one_mulVec _
  rw [hI]

lemma plate_haar_avgF_meas {d:ℕ}{w:PlateOG d→ℝ}(hw:Measurable w)
    {F:(Fin d→ℝ)→ℝ}(hF:Measurable F):Measurable (plateHaarAvgF w F):=by
  unfold plateHaarAvgF plateProbabilityAverage
  exact (plateHaarRotF_meas hw hF).stronglyMeasurable.integral_prod_left.measurable

theorem plate_haar_unweighted_radial {d:ℕ}(i:Fin d){F:(Fin d→ℝ)→ℝ}(hF:Measurable F):
    ∃f:ℝ→ℝ,Measurable f∧∀x,plateHaarAvgF (fun _:PlateOG d=>1) F x=f (actualRadius x):=by
  let P:=plateHaarAvgF (fun _:PlateOG d=>1) F
  let f:=fun r=>P (plateRadialAxis i r)
  refine ⟨f,(plate_haar_avgF_meas measurable_const hF).comp (plate_axis_continuous i).measurable,?_⟩
  intro x
  have hR:actualRadius (plateRadialAxis i (actualRadius x))=actualRadius x:=
    plate_axis_radius i _ (actual_radius_nonneg x)
  obtain ⟨R,hRx⟩:=plate_ortho_sphere_transitive _ _ hR
  have E:=plate_haar_unweighted_invariant R F (plateRadialAxis i (actualRadius x))
  change P (plateOrthoEquiv R (plateRadialAxis i (actualRadius x)))=P (plateRadialAxis i (actualRadius x)) at E
  rw [hRx] at E
  exact E

/-- The actual P0 average of every measurable representative of a
first normalized minimizer has exactly zero L² mass. This excludes the
radial component, not merely wholly radial trial functions. -/
theorem plate_first_unweighted_haar_zero {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    (T:PlateBallNormalizedTrial d)
    (hMin:T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ)
    (hF:Measurable T.F)(hG:∀j,Measurable (T.G j))(hH:∀j k,Measurable (T.H j k)):
    (∫x in actualOriginBall d,(plateHaarAvgF (fun _:PlateOG d=>1) T.F x)^2)=0:=by
  let w:PlateOG d→ℝ:=fun _=>1
  have hw:Measurable w:=measurable_const
  have hb:∀R,|w R|≤(1:ℝ):=fun R=>by simp [w]
  let F:=plateHaarAvgF w T.F
  let G:=plateHaarAvgG w T.G
  let H:=plateHaarAvgH w T.H
  have HW:PlateWeakH2 (actualOriginBall d) F G H:=plate_haar_average_weakH2 w hw zero_le_one hb T.weak hF hG hH
  have HM:(∫x in actualOriginBall d,F x)=0:=plate_haar_average_mean_zero w hw zero_le_one hb T.weak hF hG hH T.mean
  have HE:PlateBallWeakFirstEigen σ τ F G H:=
    plate_haar_average_first_eigen hτ.le hσ hσ' T hMin w hw zero_le_one hb hF hG hH
  have E:=plate_weak_first_eigen_energy HW HM HE
  obtain ⟨f,hf,hR⟩:=plate_haar_unweighted_radial ⟨0,by omega⟩ hF
  have HGap:=plate_actual_ball_radial_gradient_gap hd F G HW.1 HW.2.1 HW.2.2.2.1 HM f hf
    (Eventually.of_forall hR)
  have HC:=plate_ball_integrated_coercive hτ.le hσ hσ' HW
  rw [E] at HC
  have hC:0≤min (1-σ) (1+((d:ℝ)-1)*σ):=(lt_min (sub_pos.mpr hσ) hσ').le
  have hHess:0≤min (1-σ) (1+((d:ℝ)-1)*σ)*(∑j,∑k,∫x in actualOriginBall d,(H j k x)^2):=
    mul_nonneg hC (Finset.sum_nonneg (fun j _=>Finset.sum_nonneg (fun k _=>integral_nonneg (fun _=>sq_nonneg _))))
  have hAff:=actual_ball_variational_affine_bound hd hτ.le hσ hσ'
  have massNN:0≤∫x in actualOriginBall d,(F x)^2:=integral_nonneg (fun _=>sq_nonneg _)
  have h1:=mul_le_mul_of_nonneg_left HGap hτ.le
  have h2:=mul_le_mul_of_nonneg_right hAff massNN
  change (∫x in actualOriginBall d,(F x)^2)=0
  by_contra hne
  have hPos:=lt_of_le_of_ne massNN (Ne.symm hne)
  have hDif:0<2*((d:ℝ)+2)-((d:ℝ)+2):=by linarith [show 0≤(d:ℝ) by positivity]
  have h3:=mul_pos hτ (mul_pos hDif hPos)
  nlinarith only [HC,hHess,h1,h2,h3]

#print axioms plate_haar_unweighted_invariant
#print axioms plate_haar_unweighted_radial
#print axioms plate_first_unweighted_haar_zero
end
end ChasmanFreePlate
