import ChasmanActualHigherAngularExclusion

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1500000

lemma plate_ball_sphere_slice_integrable_ae {d:ℕ}{F:(Fin d→ℝ)→ℝ}
    (hF:Measurable F)(hFL:MemLp F 2 (volume.restrict (actualOriginBall d))):
    ∀ᵐx ∂(volume.restrict (actualOriginBall d)),Integrable (plateSphereF F x) (plateOGHaar d):=by
  let ν:=plateOGHaar d
  let μ:=volume.restrict (actualOriginBall d)
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
  have hL:=plate_weighted_function_memLp (fun _:PlateOG d=>1) measurable_const zero_le_one (fun _=>by simp) hF hFL
  have E:∀ᵐx ∂μ,Integrable (fun R=>plateHaarRotF (fun _=>1) F R x) ν:=
    (hL.integrable (by norm_num)).prod_left_ae
  simpa [plateHaarRotF,plateRotFun,plateSphereF] using E

theorem plate_first_diagonal_entry_nonzero {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    (T:PlateBallNormalizedTrial d)(hMin:T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ)
    (hF:Measurable T.F)(hG:∀j,Measurable (T.G j))(hH:∀j k,Measurable (T.H j k)):
    ∃i:Fin d,0<∫x in actualOriginBall d,(plateHaarAvgF (plateEntryWeight i i) T.F x)^2:=by
  by_contra! h
  let P(i:Fin d):=(plateHaarAvgF (plateEntryWeight i i) T.F)
  have hL(i:Fin d):MemLp (P i) 2 (volume.restrict (actualOriginBall d)):=
    plate_haar_average_function_memLp _ (plate_entry_meas i i) zero_le_one (fun R=>plate_ortho_entry_abs_le R i i) hF T.weak.1
  have hZ(i:Fin d):(∫x in actualOriginBall d,(P i x)^2)=0:=
    le_antisymm (h i) (integral_nonneg (fun _=>sq_nonneg _))
  have hAE(i:Fin d):P i=ᵐ[volume.restrict (actualOriginBall d)] (fun _=>0):=plate_ball_mass_zero_ae (hL i) (hZ i)
  have H:∀ᵐx ∂(volume.restrict (actualOriginBall d)),∀i:Fin d,P i x=0:=by
    rw [ae_all_iff]
    exact hAE
  have hI:=plate_ball_sphere_slice_integrable_ae hF T.weak.1
  have hTrace:plateHaarAvgF (plateTraceWeight d) T.F=ᵐ[volume.restrict (actualOriginBall d)] (fun _=>0):=by
    filter_upwards [H,hI] with x hx hi
    change plateHaarAvgF (plateTraceWeight d) T.F x=0
    rw [plate_haar_trace_entry_sum T.F x hi]
    have HS:(∑j,plateEntryAvg T.F j x j)=0:=Finset.sum_eq_zero (fun j _=>hx j)
    rw [HS,mul_zero]
  have E:(∫x in actualOriginBall d,(plateHaarAvgF (plateTraceWeight d) T.F x)^2)=0:=by
    have Eq:(fun x=>(plateHaarAvgF (plateTraceWeight d) T.F x)^2)=ᵐ[volume.restrict (actualOriginBall d)] (fun _=>0):=
      hTrace.mono (fun x hx=>by change (plateHaarAvgF (plateTraceWeight d) T.F x)^2=0;rw [show plateHaarAvgF (plateTraceWeight d) T.F x=0 from hx,zero_pow (by decide: (2:ℕ)≠0)])
    rw [integral_congr_ae Eq,integral_zero]
  exact (plate_actual_first_degree_one_nonzero hd hτ hσ hσ' T hMin hF hG hH).ne' E

lemma plate_diagonal_entry_profile {d:ℕ}(hd:0<d){F:(Fin d→ℝ)→ℝ}
    (hF:Measurable F)(hFL:MemLp F 2 (volume.restrict (actualOriginBall d)))(i:Fin d):
    ∃ρ:ℝ→ℝ,Measurable ρ∧
      plateHaarAvgF (plateEntryWeight i i) F=ᵐ[volume.restrict (actualOriginBall d)]
        (fun x=>ρ (actualRadius x)*(x i/actualRadius x)):=by
  let j:Fin d:=⟨0,hd⟩
  let ρ(r:ℝ):ℝ:=plateEntryAvg F i (plateRadialAxis j r) j
  have hρ:Measurable ρ:=(plate_haar_avgF_meas (plate_entry_meas j i) hF).comp (plate_axis_continuous j).measurable
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [plate_ball_sphere_slice_integrable_ae hF hFL,plate_actual_radius_ae_positive hd] with x hxI hx
  exact plate_degree_one_entry_formula F j i i x hx hxI

/-- Genuine single-coordinate degree-one first Rayleigh member of the
actual weak-H² graph, constructed from an individual diagonal-entry
Haar component of a real normalized first minimizer. It has strictly
positive mass. No classical radial regularity has been supplied. -/
theorem plate_actual_single_coordinate_first_member {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ):
    ∃(F:(Fin d→ℝ)→ℝ)(G:Fin d→(Fin d→ℝ)→ℝ)(H:Fin d→Fin d→(Fin d→ℝ)→ℝ)
      (i:Fin d)(ρ:ℝ→ℝ),
      PlateWeakH2 (actualOriginBall d) F G H ∧
      (∫x in actualOriginBall d,F x)=0 ∧
      0<(∫x in actualOriginBall d,(F x)^2) ∧
      (∫x in actualOriginBall d,plateWeakEnergy σ τ G H x)=
        plateFirstRayleigh (actualOriginBall d) σ τ*(∫x in actualOriginBall d,(F x)^2) ∧
      Measurable ρ ∧ F=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>ρ (actualRadius x)*(x i/actualRadius x)):=by
  obtain ⟨U,hU⟩:=plate_actual_ball_rayleigh_minimizer hd hτ hσ hσ'
  obtain ⟨T,hF,hG,hH,hE⟩:=plate_measurable_normalized_trial U
  have hMin:T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ:=(hE σ τ).trans hU
  obtain ⟨i,hi⟩:=plate_first_diagonal_entry_nonzero hd hτ hσ hσ' T hMin hF hG hH
  let w:=plateEntryWeight i i
  have hw:Measurable w:=plate_entry_meas i i
  have hb:∀R,|w R|≤(1:ℝ):=fun R=>plate_ortho_entry_abs_le R i i
  have hW:=plate_haar_average_weakH2 w hw zero_le_one hb T.weak hF hG hH
  have hM:=plate_haar_average_mean_zero w hw zero_le_one hb T.weak hF hG hH T.mean
  have hEig:=plate_haar_average_first_eigen hτ.le hσ hσ' T hMin w hw zero_le_one hb hF hG hH
  obtain ⟨ρ,hρ,hEq⟩:=plate_diagonal_entry_profile (by omega:0<d) hF T.weak.1 i
  exact ⟨plateHaarAvgF w T.F,plateHaarAvgG w T.G,plateHaarAvgH w T.H,i,ρ,
    hW,hM,hi,plate_weak_first_eigen_energy hW hM hEig,hρ,hEq⟩

#print axioms plate_first_diagonal_entry_nonzero
#print axioms plate_diagonal_entry_profile
#print axioms plate_actual_single_coordinate_first_member
end
end ChasmanFreePlate
