import LondonActualNeutralRotationGraph
import LondonActualNeutralDipolePairSource
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 22000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

def londonNeutralWeightedFamilyError (C L:ℝ):ℝ:=
  288*londonAtomicTail (L/6)/(1-londonAtomicTail (L/6))+2*C*londonAtomicTail (L/2)

lemma london_atomic_tail_scaled {c:ℝ}(hc:0<c):Tendsto (fun L:ℝ=>londonAtomicTail (L/c)) atTop (𝓝 0):=by
  have H:Tendsto (fun L:ℝ=>L/c) atTop atTop:=by
    convert (tendsto_const_mul_atTop_of_pos (inv_pos.mpr hc)).2 tendsto_id using 1
    funext L;simp;ring
  exact london_atomic_tail_tendsto.comp H

lemma london_neutral_weighted_family_error_limit (C:ℝ):
    Tendsto (londonNeutralWeightedFamilyError C) atTop (𝓝 0):=by
  have hT6:=london_atomic_tail_scaled (show 0<(6:ℝ) by norm_num)
  have hT2:=london_atomic_tail_scaled (show 0<(2:ℝ) by norm_num)
  have H:=((hT6.const_mul 288).div (tendsto_const_nhds.sub hT6) (show (1:ℝ)-0≠0 by norm_num)).add (hT2.const_mul (2*C))
  simpa [londonNeutralWeightedFamilyError] using H

lemma london_neutral_family_error_identity (C L:ℝ)(hL:0<L):
    L^2*(londonNeutralTrialBound (L/3)+2*(C/L^2)*londonAtomicTail (L/2))=
      londonNeutralWeightedFamilyError C L:=by
  unfold londonNeutralTrialBound londonNeutralWeightedFamilyError
  rw [show L/3/2=L/6 by ring]
  field_simp [hL.ne']
  <;> ring

/-- Uniform local neutral atomic family for the actual logarithmic-cell
asymptotic regime: all radial measurable shells inside a Dirichlet
ball, uniformly bounded by C/L² and supported outside L/2. The actual
minimizer is normalized, rotation-invariant in its physical graph,
and has both energy and dipole-weighted orbital error tending
uniformly to zero, with an absolute positive orthogonal gap. -/
theorem actual_london_neutral_uniform_family (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):
    ∃γ:ℝ,0<γ ∧ ∀C:ℝ,0≤C→∀ε:ℝ,0<ε→
      ∃L0:ℝ,0<L0 ∧ ∀L:ℝ,L0≤L→∀W:E→ℝ,Measurable W→
        (∀x:E,0≤W x ∧ W x≤C/L^2)→(∀x:E,‖x‖≤L/2→W x=0)→
        (∀(A:E≃ₗᵢ[ℝ] E)(x:E),W (A x)=W x)→
        let e:=londonNeutralDirichletInf μ W L
        let g:=londonAtomicGroundL2 μ hDim
        ∃u:LondonAtomicH1Graph μ,u∈londonAtomicDirichlet μ L ∧ ‖u.1‖=1 ∧
          londonNeutralShellEnergy μ W u=e ∧ 0<⟪u.1,g⟫_ℝ ∧ |e|<ε ∧ C/L^2<ε ∧
          londonWeightedSecondMoment μ (fun x:E=>u.1 x-g x)<ε ∧
          (∀A:E≃ₗᵢ[ℝ] E,londonAtomicRotateGraph μ A u=u) ∧
          (∀v:LondonAtomicH1Graph μ,v∈londonAtomicDirichlet μ L→⟪v.1,u.1⟫_ℝ=0→
            (γ/4)*‖v.1‖^2≤londonNeutralShellEnergy μ W v-e*‖v.1‖^2):=by
  obtain ⟨γ,hγ,hG⟩:=actual_london_neutral_local_gap μ hDim b
  refine ⟨γ,hγ,?_⟩
  intro C hC ε hε
  let η:=min (γ/24) (min (ε/2) (γ*ε/16))
  have hη:0<η:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hη1:η≤γ/24:=min_le_left _ _
  have hη2:η≤ε/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hη3:η≤γ*ε/16:=(min_le_right _ _).trans (min_le_right _ _)
  have hErrEv:∀ᶠL:ℝ in atTop,londonNeutralWeightedFamilyError C L<η:=
    (london_neutral_weighted_family_error_limit C).eventually (gt_mem_nhds hη)
  have hTailEv:∀ᶠL:ℝ in atTop,londonAtomicTail (L/6)<1:=
    (london_atomic_tail_scaled (show 0<(6:ℝ) by norm_num)).eventually (gt_mem_nhds zero_lt_one)
  have hMomentLimit:Tendsto londonAtomicMomentTail atTop (𝓝 0):=by
    have H:=actual_london_hydrogen_moment_limit.const_mul (-4)
    change Tendsto (fun L:ℝ=> -4*londonHydrogenMomentPrimitive L) atTop (𝓝 0)
    simpa using H
  have hMomentEv:∀ᶠL:ℝ in atTop,londonAtomicMomentTail L<ε/2:=
    hMomentLimit.eventually (gt_mem_nhds (show 0<ε/2 by positivity))
  have hδlim:Tendsto (fun L:ℝ=>C/L^2) atTop (𝓝 0):=by
    have hX:Tendsto (fun L:ℝ=>L^2) atTop atTop:=tendsto_pow_atTop (by norm_num:2≠0)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hX).const_mul C
  have hδEv:∀ᶠL:ℝ in atTop,C/L^2<min (γ/8) ε:=
    hδlim.eventually (gt_mem_nhds (lt_min (by positivity) hε))
  have hAll:∀ᶠL:ℝ in atTop,1≤L ∧ londonNeutralWeightedFamilyError C L<η ∧ londonAtomicTail (L/6)<1 ∧
      londonAtomicMomentTail L<ε/2 ∧ C/L^2<min (γ/8) ε:=by
    filter_upwards [eventually_ge_atTop (1:ℝ),hErrEv,hTailEv,hMomentEv,hδEv] with L hL hEr hTa hMo hδ
    exact ⟨hL,hEr,hTa,hMo,hδ⟩
  obtain ⟨L0,hL0⟩:=eventually_atTop.1 hAll
  let Lmin:=max 1 L0
  refine ⟨Lmin,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro L hL W hWM hWB hInner hRad e g
  obtain ⟨hL1,hErr,hTail,hMom,hδ⟩:=hL0 L ((le_max_right _ _).trans hL)
  have hLpos:0<L:=zero_lt_one.trans_le hL1
  let δ:=C/L^2
  let R:=L/3
  let r:=L/2
  let Δ:=londonNeutralTrialBound R+2*δ*londonAtomicTail r
  have hδ0:0≤δ:=by unfold δ;positivity
  have hδγ:δ≤γ/8:=hδ.le.trans (min_le_left _ _)
  have hδE:δ<ε:=hδ.trans_le (min_le_right _ _)
  have hR:0<R:=by unfold R;positivity
  have hr:0≤r:=by unfold r;positivity
  have hT:londonAtomicTail (R/2)<1:=by unfold R;rw [show L/3/2=L/6 by ring];exact hTail
  have hΔ0:0≤Δ:=by
    unfold Δ londonNeutralTrialBound
    have hTN:0≤londonAtomicTail (R/2):=by unfold londonAtomicTail;positivity
    have hP:0≤londonAtomicTail r:=by unfold londonAtomicTail;positivity
    exact add_nonneg (div_nonneg (mul_nonneg (by positivity) hTN) (sub_nonneg.mpr hT.le)) (by positivity)
  have hΔErr:L^2*Δ<η:=(london_neutral_family_error_identity C L hLpos).trans_lt hErr
  have hΔ:Δ<η:=by
    have H:=mul_le_mul_of_nonneg_right (show 1≤L^2 by nlinarith only [hL1,sq_nonneg (L-1)]) hΔ0
    linarith only [H,hΔErr]
  have hΔγ:Δ≤γ/12:=by linarith only [hΔ,hη1,hγ]
  obtain ⟨u,hu,hMu,hQu,ha,heL,heU,hDist,hUnique,hSpectral⟩:=hG W hWM δ hδ0 hδγ hWB R L r hR
      (by unfold R;linarith only [hLpos]) hr hInner hT hΔγ
  have hE:|e|<ε:=by
    have h1:0≤londonNeutralTrialBound R:=by
      unfold londonNeutralTrialBound
      exact div_nonneg (mul_nonneg (by positivity) (by unfold londonAtomicTail;positivity)) (sub_nonneg.mpr hT.le)
    have h2:0≤2*δ*londonAtomicTail r:=by unfold londonAtomicTail;positivity
    apply abs_lt.mpr
    constructor <;> (change -2*δ*londonAtomicTail r≤e at heL;change e≤londonNeutralTrialBound R at heU;unfold Δ at hΔ;linarith only [heL,heU,h1,h2,hΔ,hη2,hε])
  have hWeighted:=actual_london_neutral_weighted_difference μ hDim hLpos.le u hu
  have hDw:londonWeightedSecondMoment μ (fun x:E=>u.1 x-g x)<ε:=by
    have H:=mul_le_mul_of_nonneg_left hDist (sq_nonneg L)
    have hId:L^2*(4*Δ/γ)=4*(L^2*Δ)/γ:=by ring
    rw [hId] at H
    have H2:4*(L^2*Δ)/γ<ε/4:=by
      apply (div_lt_iff₀ hγ).2
      linarith only [hΔErr,hη3]
    have H3:=hWeighted.2
    unfold londonWeightedSecondMoment
    change (∫x:E,‖x‖^2*(u.1 x-g x)^2 ∂μ)≤L^2*‖u.1-g‖^2+londonAtomicMomentTail L at H3
    linarith only [H,H2,H3,hMom,hε]
  have hRot:∀A:E≃ₗᵢ[ℝ] E,londonAtomicRotateGraph μ A u=u:=by
    apply actual_london_neutral_minimizer_rotation_invariant μ hDim W hRad L u hu hMu ha
    intro v hv hm hQ hp
    exact hUnique v hv hm (hQ.trans hQu) hp
  exact ⟨u,hu,hMu,hQu,ha,hE,hδE,hDw,hRot,hSpectral⟩

#print axioms actual_london_neutral_uniform_family
end
end LondonLower
