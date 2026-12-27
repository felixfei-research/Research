import ChasmanActualWeakPlateFactors

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1500000

lemma plate_haar_trace_commutes {d:ℕ}(w:PlateOG d→ℝ)(hw:Measurable w)
    {C:ℝ}(hC:0≤C)(hwb:∀R,|w R|≤C)
    {F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}{H:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (T:PlateWeakH2 (actualOriginBall d) F G H)
    (hF:Measurable F)(hG:∀j,Measurable (G j))(hH:∀j k,Measurable (H j k)):
    plateTraceH (plateHaarAvgH w H)=ᵐ[volume.restrict (actualOriginBall d)]
      plateHaarAvgF w (plateTraceH H):=by
  let μ:=volume.restrict (actualOriginBall d)
  let ν:=plateOGHaar d
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
  obtain ⟨_,_,HL⟩:=plate_weighted_ortho_families_memLp w hw hC hwb T hF hG hH
  have A(j:Fin d):∀ᵐx ∂μ,Integrable (fun R=>plateHaarRotH w H j j R x) ν:=
    ((HL j j).integrable (by norm_num)).prod_left_ae
  have B:∀ᵐx ∂μ,∀j:Fin d,Integrable (fun R=>plateHaarRotH w H j j R x) ν:=by
    rw [ae_all_iff];exact A
  filter_upwards [B] with x hx
  change (∑j,∫R,plateHaarRotH w H j j R x ∂ν)=∫R,plateHaarRotF w (plateTraceH H) R x ∂ν
  rw [←integral_finset_sum Finset.univ (fun j _=>hx j)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun R=>by
    unfold plateHaarRotH plateHaarRotF plateRotFun plateTraceH
    change (∑j,w R*plateRotHess R⁻¹ H j j x)=w R*∑j,H j j (plateOrthoEquiv R⁻¹ x)
    rw [←Finset.mul_sum,plate_ortho_trace])

lemma plate_trace_measurable {d:ℕ}{H:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (hH:∀j k,Measurable (H j k)):Measurable (plateTraceH H):=by
  unfold plateTraceH
  exact Finset.measurable_sum _ (fun j _=>hH j j)

/-- A genuine single-coordinate variational first eigenfunction has
a pair of actual L² Helmholtz and modified Helmholtz factors with the same
single angular coordinate, established by commuting the Hessian trace
with the real Haar average. Both equations hold against every compact
smooth test on the open ball. No classical radial profile is assumed. -/
theorem plate_actual_single_coordinate_factor_distributions {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ):
    let s:=actualBallFrequency d σ τ
    let b:=s+τ
    ∃(F:(Fin d→ℝ)→ℝ)(G:Fin d→(Fin d→ℝ)→ℝ)(H:Fin d→Fin d→(Fin d→ℝ)→ℝ)
      (i:Fin d)(ρU ρV:ℝ→ℝ),
      PlateWeakH2 (actualOriginBall d) F G H ∧
      (∫x in actualOriginBall d,F x)=0 ∧
      0<(∫x in actualOriginBall d,(F x)^2) ∧
      (∫x in actualOriginBall d,plateWeakEnergy σ τ G H x)=
        plateFirstRayleigh (actualOriginBall d) σ τ*(∫x in actualOriginBall d,(F x)^2) ∧
      Measurable ρU ∧ Measurable ρV ∧
      let U:=plateHelmholtzFactor s b F H
      let V:=plateModifiedFactor s b F H
      MemLp U 2 (volume.restrict (actualOriginBall d)) ∧
      MemLp V 2 (volume.restrict (actualOriginBall d)) ∧
      (∀x,U x+V x=F x) ∧
      (∀T:PlateCompactTest d,plateBallPair U T.laplace.f= -s*plateBallPair U T.f) ∧
      (∀T:PlateCompactTest d,plateBallPair V T.laplace.f=b*plateBallPair V T.f) ∧
      U=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>ρU (actualRadius x)*(x i/actualRadius x)) ∧
      V=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>ρV (actualRadius x)*(x i/actualRadius x)):=by
  let s:=actualBallFrequency d σ τ
  let b:=s+τ
  have hpos:=plate_actual_ball_rayleigh_positive hd hτ hσ hσ'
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
  have hTr:=plate_haar_trace_commutes w hw zero_le_one hb T.weak hF hG hH
  obtain ⟨ρ,hρ,hEq⟩:=plate_diagonal_entry_profile (by omega:0<d) hF T.weak.1 i
  obtain ⟨ζ,hζ,hζEq⟩:=plate_diagonal_entry_profile (by omega:0<d)
    (plate_trace_measurable hH) (plate_trace_hessian_memLp T.weak) i
  have J:plateTraceH (plateHaarAvgH w T.H)=ᵐ[volume.restrict (actualOriginBall d)]
    (fun x=>ζ (actualRadius x)*(x i/actualRadius x)):=hTr.trans hζEq
  have K:=plate_actual_first_factor_distributions hd hτ hpos hW hM hEig
  dsimp only [] at K
  let ρU(r:ℝ):ℝ:=(b/(s+b))*ρ r+(-1/(s+b))*ζ r
  let ρV(r:ℝ):ℝ:=(s/(s+b))*ρ r+(1/(s+b))*ζ r
  have hρU:Measurable ρU:=(measurable_const.mul hρ).add (measurable_const.mul hζ)
  have hρV:Measurable ρV:=(measurable_const.mul hρ).add (measurable_const.mul hζ)
  dsimp only []
  refine ⟨plateHaarAvgF w T.F,plateHaarAvgG w T.G,plateHaarAvgH w T.H,i,ρU,ρV,
    hW,hM,hi,plate_weak_first_eigen_energy hW hM hEig,hρU,hρV,K.1,K.2.1,K.2.2.1,
    K.2.2.2.1,K.2.2.2.2,?_,?_⟩
  · filter_upwards [hEq,J] with x hx hJ
    change plateHelmholtzFactor s b (plateHaarAvgF w T.F) (plateHaarAvgH w T.H) x=_
    unfold plateHelmholtzFactor ρU
    rw [show plateHaarAvgF w T.F x=ρ (actualRadius x)*(x i/actualRadius x) from hx,
      show plateTraceH (plateHaarAvgH w T.H) x=ζ (actualRadius x)*(x i/actualRadius x) from hJ]
    ring
  · filter_upwards [hEq,J] with x hx hJ
    change plateModifiedFactor s b (plateHaarAvgF w T.F) (plateHaarAvgH w T.H) x=_
    unfold plateModifiedFactor ρV
    rw [show plateHaarAvgF w T.F x=ρ (actualRadius x)*(x i/actualRadius x) from hx,
      show plateTraceH (plateHaarAvgH w T.H) x=ζ (actualRadius x)*(x i/actualRadius x) from hJ]
    ring

#print axioms plate_haar_trace_commutes
#print axioms plate_actual_single_coordinate_factor_distributions
end
end ChasmanFreePlate
