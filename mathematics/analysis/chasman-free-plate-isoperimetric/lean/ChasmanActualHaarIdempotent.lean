import ChasmanActualHaarProjection

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1000000

lemma plate_haar_avg_ae_congr {d:ℕ}
    (w:PlateOG d→ℝ)(hw:Measurable w)
    {F f:(Fin d→ℝ)→ℝ}(hF:Measurable F)(hf:Measurable f)
    (heq:F=ᵐ[volume.restrict (actualOriginBall d)] f):
    plateHaarAvgF w F=ᵐ[volume.restrict (actualOriginBall d)] plateHaarAvgF w f:=by
  let ν:=plateOGHaar d
  let μ:=volume.restrict (actualOriginBall d)
  have pMeas:MeasurableSet {z:PlateOG d×(Fin d→ℝ)|plateHaarRotF w F z.1 z.2=plateHaarRotF w f z.1 z.2}:=
    measurableSet_eq_fun (plateHaarRotF_meas hw hF) (plateHaarRotF_meas hw hf)
  have hOne:∀ᵐR ∂ν,∀ᵐx ∂μ,plateHaarRotF w F R x=plateHaarRotF w f R x:=by
    refine Eventually.of_forall (fun R=>?_ )
    have E:∀ᵐx ∂μ,F (plateOrthoEquiv R⁻¹ x)=f (plateOrthoEquiv R⁻¹ x):=
      (plate_ortho_map_ball R⁻¹).quasiMeasurePreserving.ae heq
    exact E.mono (fun x hx=>by unfold plateHaarRotF plateRotFun;rw [hx])
  have hTwo:∀ᵐx ∂μ,∀ᵐR ∂ν,plateHaarRotF w F R x=plateHaarRotF w f R x:=
    (Measure.ae_ae_comm pMeas).mp hOne
  exact hTwo.mono (fun x hx=>integral_congr_ae hx)

/-- Exact idempotence of the actual trace Haar operator on the first
eigenspace in the L² almost-everywhere sense. -/
theorem plate_actual_trace_first_idempotent {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    (T:PlateBallNormalizedTrial d)
    (hMin:T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ)
    (hF:Measurable T.F)(hG:∀j,Measurable (T.G j))(hH:∀j k,Measurable (T.H j k)):
    let w:=plateTraceWeight d
    plateHaarAvgF w (plateHaarAvgF w T.F)=ᵐ[volume.restrict (actualOriginBall d)] plateHaarAvgF w T.F:=by
  dsimp only
  let w:=plateTraceWeight d
  have hw:Measurable w:=plateTraceWeight_meas d
  let P:=plateHaarAvgF w T.F
  obtain ⟨ρ,hρ,hP⟩:∃ρ:Fin d→ℝ→ℝ,(∀j,Measurable (ρ j))∧
      P=ᵐ[volume.restrict (actualOriginBall d)] plateDegreeOneFunction ρ:=
    (plate_actual_trace_first_sector hd hτ hσ hσ' T hMin hF hG hH).2.2.2
  have E:=plate_haar_avg_ae_congr w hw (plate_haar_avgF_meas hw hF) (plate_degree_one_function_meas ρ hρ) hP
  have I:plateHaarAvgF w (plateDegreeOneFunction ρ)=plateDegreeOneFunction ρ:=funext (plate_haar_degree_one_identity ρ)
  rw [I] at E
  exact E.trans hP.symm

#print axioms plate_haar_avg_ae_congr
#print axioms plate_actual_trace_first_idempotent
end
end ChasmanFreePlate
