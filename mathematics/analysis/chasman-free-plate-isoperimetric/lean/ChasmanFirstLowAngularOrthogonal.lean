import ChasmanHaarSelfAdjoint

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1200000

lemma plate_ball_mass_zero_ae {d:ℕ}{F:(Fin d→ℝ)→ℝ}
    (hF:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (h:(∫x in actualOriginBall d,F x^2)=0):
    F=ᵐ[volume.restrict (actualOriginBall d)] (fun _=>0):=by
  have H:∀ᵐx ∂volume.restrict (actualOriginBall d),F x^2=0:=
    (integral_eq_zero_iff_of_nonneg (fun x=>sq_nonneg (F x)) hF.integrable_sq).1 h
  exact H.mono (fun x hx=>pow_eq_zero hx)

lemma plate_haar_average_function_memLp {d:ℕ}(w:PlateOG d→ℝ)(hw:Measurable w)
    {C:ℝ}(hC:0≤C)(hb:∀R,|w R|≤C)
    {F:(Fin d→ℝ)→ℝ}(hF:Measurable F)(hFL:MemLp F 2 (volume.restrict (actualOriginBall d))):
    MemLp (plateHaarAvgF w F) 2 (volume.restrict (actualOriginBall d)):=by
  let μ:=volume.restrict (actualOriginBall d)
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
  exact plate_probability_average_memLp (plateOGHaar d) μ _
    (plate_weighted_function_memLp w hw hC hb hF hFL)

lemma plate_ball_pair_zero_left {d:ℕ}{F f:(Fin d→ℝ)→ℝ}
    (h:F=ᵐ[volume.restrict (actualOriginBall d)] (fun _=>0)):
    plateBallPair F f=0:=by
  unfold plateBallPair
  have H:(fun x=>F x*f x)=ᵐ[volume.restrict (actualOriginBall d)] (fun _=>0):=
    h.mono (fun x hx=>by change F x*f x=0;rw [show F x=0 from hx,zero_mul])
  rw [integral_congr_ae H,integral_zero]

/-- Every actual first minimizing function is orthogonal to all
measurable square-integrable radial tests. No smoothness of the tests
or angular separation is needed. -/
theorem plate_first_radial_orthogonal {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    (T:PlateBallNormalizedTrial d)
    (hMin:T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ)
    (hF:Measurable T.F)(hG:∀j,Measurable (T.G j))(hH:∀j k,Measurable (T.H j k))
    (f:ℝ→ℝ)(hf:Measurable f)(hfL:MemLp (fun x:Fin d→ℝ=>f (actualRadius x)) 2
      (volume.restrict (actualOriginBall d))):
    plateBallPair T.F (fun x=>f (actualRadius x))=0:=by
  let w:PlateOG d→ℝ:=fun _=>1
  have hw:Measurable w:=measurable_const
  have hb:∀R,|w R|≤(1:ℝ):=fun _=>by simp [w]
  have hP:=plate_first_unweighted_haar_zero hd hτ hσ hσ' T hMin hF hG hH
  have hPL:=plate_haar_average_function_memLp w hw zero_le_one hb hF T.weak.1
  have hP0:=plate_ball_mass_zero_ae hPL hP
  have E:=plate_haar_self_adjoint w hw zero_le_one hb (fun _=>rfl) hF
    (hf.comp actual_radius_continuous.measurable) T.weak.1 hfL
  have hI:plateHaarAvgF w (fun x=>f (actualRadius x))=(fun x:Fin d→ℝ=>f (actualRadius x)):=
    funext (plate_unweighted_radial_identity f)
  change plateBallPair (plateHaarAvgF w T.F) (fun x=>f (actualRadius x))=plateBallPair T.F (plateHaarAvgF w (fun x=>f (actualRadius x))) at E
  rw [hI,plate_ball_pair_zero_left hP0] at E
  exact E.symm

/-- If the trace projection had zero mass, the actual first
minimizer would be orthogonal to every genuine degree-one test,
including all measurable square-integrable radial profiles. -/
theorem plate_first_degree_one_orthogonal_if_zero {d:ℕ}
    (T:PlateBallNormalizedTrial d)
    (hF:Measurable T.F)
    (hP:(∫x in actualOriginBall d,(plateHaarAvgF (plateTraceWeight d) T.F x)^2)=0)
    (ρ:Fin d→ℝ→ℝ)(hρ:∀j,Measurable (ρ j))
    (hρL:MemLp (plateDegreeOneFunction ρ) 2 (volume.restrict (actualOriginBall d))):
    plateBallPair T.F (plateDegreeOneFunction ρ)=0:=by
  let w:=plateTraceWeight d
  have hw:Measurable w:=plateTraceWeight_meas d
  have hb:∀R,|w R|≤(d:ℝ)^2:=plateTraceWeight_bound d
  have hPL:=plate_haar_average_function_memLp w hw (sq_nonneg (d:ℝ)) hb hF T.weak.1
  have hP0:=plate_ball_mass_zero_ae hPL hP
  have E:=plate_haar_self_adjoint w hw (sq_nonneg (d:ℝ)) hb (plate_trace_weight_inversion d)
    hF (plate_degree_one_function_meas ρ hρ) T.weak.1 hρL
  have hI:plateHaarAvgF w (plateDegreeOneFunction ρ)=plateDegreeOneFunction ρ:=
    funext (plate_haar_degree_one_identity ρ)
  rw [hI,plate_ball_pair_zero_left hP0] at E
  exact E.symm

#print axioms plate_first_radial_orthogonal
#print axioms plate_first_degree_one_orthogonal_if_zero
end
end ChasmanFreePlate
