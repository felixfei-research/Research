import ChasmanAngularEnergyComparison

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1500000

/-- Exact second angular gap on the actual physical first minimizing
function under the hypothesis of vanishing P1. No angular spectral
or regularity premise remains; density is only in L². -/
theorem plate_actual_first_higher_angular_gap_if_zero {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    (T:PlateBallNormalizedTrial d)(hMin:T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ)
    (hF:Measurable T.F)(hG:∀j,Measurable (T.G j))(hH:∀j k,Measurable (T.H j k))
    (hP:(∫x in actualOriginBall d,(plateHaarAvgF (plateTraceWeight d) T.F x)^2)=0):
    2*(d:ℝ)≤plateAngularEnergy T.G:=by
  by_contra! h
  have hD:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  let E:=plateAngularEnergy T.G
  let ε:ℝ:=(2*(d:ℝ)-E)/(4*(d:ℝ))
  have hε:0<ε:=div_pos (sub_pos.mpr h) (by positivity)
  obtain ⟨n,p,herr⟩:=plate_angular_probes_dense T.F T.weak.1 hε
  have H:=plate_first_angular_gap_probe hd hτ hσ hσ' T hMin hF hG hH hP n p
  have hE:2*(d:ℝ)*(1-ε)≤E:=(mul_le_mul_of_nonneg_left (sub_le_sub_left herr _) (by positivity)).trans H
  have hεE:ε*(4*(d:ℝ))=2*(d:ℝ)-E:=by unfold ε;field_simp [hD.ne']
  change E<2*(d:ℝ) at h
  nlinarith only [hE,hεE,h]

/-- The genuine trace projection of every measurable first minimizer
has strictly positive L² mass, including dimension two. This closes
the missing higher angular exclusion with the original physical
coercivity and affine Rayleigh bound. -/
theorem plate_actual_first_degree_one_nonzero {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    (T:PlateBallNormalizedTrial d)(hMin:T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ)
    (hF:Measurable T.F)(hG:∀j,Measurable (T.G j))(hH:∀j k,Measurable (T.H j k)):
    0<∫x in actualOriginBall d,(plateHaarAvgF (plateTraceWeight d) T.F x)^2:=by
  have NN:0≤∫x in actualOriginBall d,(plateHaarAvgF (plateTraceWeight d) T.F x)^2:=
    integral_nonneg (fun _=>sq_nonneg _)
  by_contra! h
  have H0:=le_antisymm h NN
  have hgap:=plate_actual_first_higher_angular_gap_if_zero hd hτ hσ hσ' T hMin hF hG hH H0
  have hD:(2:ℝ)≤d:=by exact_mod_cast hd
  have hPos:0<plateAngularEnergy T.G:=by linarith only [hgap,hD]
  have hStrict:=plate_angular_energy_strict_lt_gradient T.weak.2.1 hPos
  have hBig:(d:ℝ)+2<∑j,∫x in actualOriginBall d,(T.G j x)^2:=by linarith only [hD,hgap,hStrict]
  have hC:=plate_ball_integrated_coercive hτ.le hσ hσ' T.weak
  have hHess:0≤min (1-σ) (1+((d:ℝ)-1)*σ)*(∑j,∑k,∫x in actualOriginBall d,(T.H j k x)^2):=
    mul_nonneg (lt_min (sub_pos.mpr hσ) hσ').le
      (Finset.sum_nonneg (fun j _=>Finset.sum_nonneg (fun k _=>integral_nonneg (fun _=>sq_nonneg _))))
  change _≤T.energy σ τ at hC
  rw [hMin] at hC
  have hAff:=actual_ball_variational_affine_bound hd hτ.le hσ hσ'
  have H:=mul_lt_mul_of_pos_left hBig hτ
  linarith only [hC,hHess,hAff,H]

/-- Existence of a genuinely nonzero angular degree-one first variational
member with full weak-H² graph, exact first-dimensional radial-vector
profile and original first Rayleigh energy. Single coordinate
isolation and regular radial Bessel representation are separate. -/
theorem plate_actual_ball_nonzero_degree_one_member {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ):
    ∃(F:(Fin d→ℝ)→ℝ)(G:Fin d→(Fin d→ℝ)→ℝ)(H:Fin d→Fin d→(Fin d→ℝ)→ℝ),
      PlateWeakH2 (actualOriginBall d) F G H ∧
      (∫x in actualOriginBall d,F x)=0 ∧
      0<(∫x in actualOriginBall d,(F x)^2) ∧
      (∫x in actualOriginBall d,plateWeakEnergy σ τ G H x)=
        plateFirstRayleigh (actualOriginBall d) σ τ*(∫x in actualOriginBall d,(F x)^2) ∧
      ∃ρ:Fin d→ℝ→ℝ,(∀j,Measurable (ρ j))∧
      F=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>∑j,ρ j (actualRadius x)*(x j/actualRadius x)):=by
  obtain ⟨U,hU⟩:=plate_actual_ball_rayleigh_minimizer hd hτ hσ hσ'
  obtain ⟨T,hF,hG,hH,hE⟩:=plate_measurable_normalized_trial U
  have hMin: T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ:=(hE σ τ).trans hU
  let w:=plateTraceWeight d
  obtain ⟨HW,HM,HE,hρ⟩:=plate_actual_trace_first_sector hd hτ hσ hσ' T hMin hF hG hH
  exact ⟨plateHaarAvgF w T.F,plateHaarAvgG w T.G,plateHaarAvgH w T.H,HW,HM,
    plate_actual_first_degree_one_nonzero hd hτ hσ hσ' T hMin hF hG hH,HE,hρ⟩

#print axioms plate_actual_first_higher_angular_gap_if_zero
#print axioms plate_actual_first_degree_one_nonzero
#print axioms plate_actual_ball_nonzero_degree_one_member
end
end ChasmanFreePlate
