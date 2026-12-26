import LondonActualNeutralUniformFamily
import LondonActualPhysicalPauliSlots
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 19000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonLocalPairDipoleSource (e:E)(u v:LondonAtomicH1Graph μ)(p:E×E):ℝ:=
  londonDipoleAngular e p.1 p.2*u.1 p.1*v.1 p.2

lemma london_atomic_ground_weighted_moment (hDim:Module.finrank ℝ E=3):
    Integrable (fun x:E=>‖x‖^2*((londonAtomicGroundL2 μ hDim) x)^2) μ ∧
      londonWeightedSecondMoment μ (londonAtomicGroundL2 μ hDim)=3:=by
  have H:=actual_london_hydrogen_physical_second_moment μ hDim
  have hEq:(fun x:E=>‖x‖^2*((londonAtomicGroundL2 μ hDim) x)^2)=ᶠ[ae μ] (fun x:E=>‖x‖^2*(londonHydrogenOrbital μ x)^2):=by
    filter_upwards [(londonAtomicGroundMemLp μ hDim).coeFn_toLp] with x hx
    change ‖x‖^2*((londonAtomicGroundL2 μ hDim) x)^2=_
    rw [show (londonAtomicGroundL2 μ hDim) x=londonHydrogenOrbital μ x from hx]
  exact ⟨H.1.congr hEq.symm,(integral_congr_ae hEq).trans H.2⟩

lemma london_local_weighted_moment_from_difference (hDim:Module.finrank ℝ E=3)(u:LondonAtomicH1Graph μ)
    (hD:Integrable (fun x:E=>‖x‖^2*(u.1 x-(londonAtomicGroundL2 μ hDim) x)^2) μ):
    Integrable (fun x:E=>‖x‖^2*(u.1 x)^2) μ ∧
    londonWeightedSecondMoment μ u.1≤2*londonWeightedSecondMoment μ (fun x:E=>u.1 x-(londonAtomicGroundL2 μ hDim) x)+6:=by
  let g:=londonAtomicGroundL2 μ hDim
  let A:=fun x:E=>‖x‖^2*(u.1 x-g x)^2
  let B:=fun x:E=>‖x‖^2*(g x)^2
  have hG:=london_atomic_ground_weighted_moment μ hDim
  have hPoint:∀x:E,‖x‖^2*(u.1 x)^2≤2*A x+2*B x:=by
    intro x
    have H:=mul_le_mul_of_nonneg_left (show (u.1 x)^2≤2*(u.1 x-g x)^2+2*(g x)^2 by nlinarith [sq_nonneg (u.1 x-2*g x)]) (sq_nonneg ‖x‖)
    unfold A B
    nlinarith only [H]
  have hUi:Integrable (fun x:E=>‖x‖^2*(u.1 x)^2) μ:=by
    apply ((hD.const_mul 2).add (hG.1.const_mul 2)).mono' ((continuous_norm.pow 2).aestronglyMeasurable.mul ((Lp.memLp u.1).1.pow 2))
    filter_upwards [] with x
    change |‖x‖^2*(u.1 x)^2|≤_
    rw [abs_of_nonneg (by positivity)]
    exact hPoint x
  have HH:=integral_mono hUi ((hD.const_mul 2).add (hG.1.const_mul 2)) hPoint
  change (∫x:E,‖x‖^2*(u.1 x)^2 ∂μ)≤∫x:E,2*A x+2*B x ∂μ at HH
  rw [integral_add (hD.const_mul 2) (hG.1.const_mul 2),integral_const_mul,integral_const_mul] at HH
  have hGN:(∫x:E,B x ∂μ)=3:=hG.2
  rw [hGN] at HH
  refine ⟨hUi,?_⟩
  unfold londonWeightedSecondMoment
  linarith only [HH]

/-- Actual local dipole source on the normalized physical Dirichlet
orbitals converges in the exact canonical pair L² space with an
orientation-uniform explicit bound. -/
theorem actual_london_local_pair_source_L2 (hDim:Module.finrank ℝ E=3)(e:E)(he:‖e‖=1)
    (u v:LondonAtomicH1Graph μ){L R η:ℝ}(hL:0≤L)(hR:0≤R)(hu:u∈londonAtomicDirichlet μ L)(hv:v∈londonAtomicDirichlet μ R)(hη:0≤η)
    (hU:londonWeightedSecondMoment μ (fun x:E=>u.1 x-(londonAtomicGroundL2 μ hDim) x)≤η)
    (hV:londonWeightedSecondMoment μ (fun x:E=>v.1 x-(londonAtomicGroundL2 μ hDim) x)≤η):
    ∃hD:MemLp (londonLocalPairDipoleSource μ e u v) 2 (μ.prod μ),
      ‖hD.toLp (londonLocalPairDipoleSource μ e u v)-londonC6SourceLp μ hDim e he‖^2≤32*η*(2*η+9):=by
  let g:=londonAtomicGroundL2 μ hDim
  have H1:=actual_london_neutral_weighted_difference μ hDim hL u hu
  have H2:=actual_london_neutral_weighted_difference μ hDim hR v hv
  have hUdi:Integrable (fun x:E=>‖x‖^2*(u.1 x-g x)^2) μ:=by
    apply H1.1.norm.integrable_sq.congr
    filter_upwards [] with x
    change ‖(u.1 x-g x)•x‖^2=_
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs];ring
  have hVdi:Integrable (fun x:E=>‖x‖^2*(v.1 x-g x)^2) μ:=by
    apply H2.1.norm.integrable_sq.congr
    filter_upwards [] with x
    change ‖(v.1 x-g x)•x‖^2=_
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs];ring
  have hUM:=london_local_weighted_moment_from_difference μ hDim u hUdi
  have hVM:=london_local_weighted_moment_from_difference μ hDim v hVdi
  have hGM:=london_atomic_ground_weighted_moment μ hDim
  have hDiff:=actual_london_local_dipole_source_difference μ e he u.1 v.1 g g
      (Lp.memLp u.1).1 (Lp.memLp v.1).1 (Lp.memLp g).1 (Lp.memLp g).1 hUdi hVdi hVM.1 hGM.1
  have hD:=actual_london_local_dipole_source_norm μ e he u.1 v.1 (Lp.memLp u.1).1 (Lp.memLp v.1).1 hUM.1 hVM.1
  let A:=londonLocalPairDipoleSource μ e u v
  let B:=fun p:E×E=>londonDipoleAngular e p.1 p.2*g p.1*g p.2
  let D:=fun p:E×E=>londonDipoleAngular e p.1 p.2*(u.1 p.1*v.1 p.2-g p.1*g p.2)
  have hA:MemLp A 2 (μ.prod μ):=hD.1
  have hB:MemLp B 2 (μ.prod μ):=(actual_london_local_dipole_source_norm μ e he g g (Lp.memLp g).1 (Lp.memLp g).1 hGM.1 hGM.1).1
  have hDL:MemLp D 2 (μ.prod μ):=hDiff.1
  have hBE:hB.toLp B=londonC6SourceLp μ hDim e he:=by
    unfold londonC6SourceLp
    apply Lp.ext
    have hGF:∀ᵐp:E×E ∂μ.prod μ,g p.1=londonHydrogenOrbital μ p.1:=(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae (londonAtomicGroundMemLp μ hDim).coeFn_toLp
    have hGS:∀ᵐp:E×E ∂μ.prod μ,g p.2=londonHydrogenOrbital μ p.2:=(Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae (londonAtomicGroundMemLp μ hDim).coeFn_toLp
    filter_upwards [hB.coeFn_toLp,(actual_london_c6_physical_source μ hDim e he).1.coeFn_toLp,hGF,hGS] with p h1 h2 h3 h4
    rw [h1,h2]
    change londonDipoleAngular e p.1 p.2*g p.1*g p.2=londonC6Source μ e p
    change g p.1=londonHydrogenOrbital μ p.1 at h3
    change g p.2=londonHydrogenOrbital μ p.2 at h4
    rw [h3,h4]
    rfl
  have hEq:hA.toLp A-hB.toLp B=hDL.toLp D:=by
    rw [←MemLp.toLp_sub]
    apply MemLp.toLp_congr
    filter_upwards [] with p
    change A p-B p=D p
    unfold A B D londonLocalPairDipoleSource
    ring
  refine ⟨hA,?_⟩
  rw [←hBE,hEq,london_pauli_real_l2_norm_sq (μ.prod μ) D hDL]
  have hVbound:londonWeightedSecondMoment μ v.1≤2*η+6:=by linarith only [hVM.2,hV]
  have hV0:0≤londonWeightedSecondMoment μ v.1:=integral_nonneg (fun _=>by positivity)
  have hU0:0≤londonWeightedSecondMoment μ (fun x:E=>u.1 x-g x):=integral_nonneg (fun _=>by positivity)
  have hA1:=mul_le_mul hU hVbound hV0 hη
  have hA2:=mul_le_mul_of_nonneg_left hV (show 0≤(3:ℝ) by norm_num)
  have hDiffN:(∫p:E×E,(D p)^2 ∂μ.prod μ)≤32*(londonWeightedSecondMoment μ (fun x=>u.1 x-g x)*londonWeightedSecondMoment μ v.1+londonWeightedSecondMoment μ g*londonWeightedSecondMoment μ (fun x=>v.1 x-g x)):=hDiff.2
  rw [hGM.2] at hDiffN
  nlinarith only [hDiffN,hA1,hA2]

#print axioms actual_london_local_pair_source_L2
end
end LondonLower
