import LondonActualC6Source
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I]

def londonRotatePair (u:E≃ₗᵢ[ℝ] E)(ψ:E→E→ℝ)(x z:E):ℝ:=ψ (u.symm x) (u.symm z)

lemma london_orthogonal_haar_preserves (u:E≃ₗᵢ[ℝ] E):MeasurePreserving u μ μ:=by
  have hmap:μ.map u=μ:=by
    have H:=Measure.isAddLeftInvariant_eq_smul μ (volume:Measure E)
    conv_lhs => rw [H,Measure.map_smul,u.measurePreserving.map_eq]
    exact H.symm
  exact ⟨u.continuous.measurable,hmap⟩

lemma london_rotate_pair_slope (u:E≃ₗᵢ[ℝ] E)(ψ:E→E→ℝ)(x z v:E):
    londonPairSlopeL (londonRotatePair u ψ) (u x) (u z) v=londonPairSlopeL ψ x z (u.symm v) ∧
    londonPairSlopeR (londonRotatePair u ψ) (u x) (u z) v=londonPairSlopeR ψ x z (u.symm v):=by
  constructor
  · unfold londonPairSlopeL londonRotatePair
    simp_rw [map_add,map_smul,u.symm_apply_apply]
  · unfold londonPairSlopeR londonRotatePair
    simp_rw [map_add,map_smul,u.symm_apply_apply]

/-- Physical two-site form is basis independent, not merely
invariant under a chosen coordinate permutation. -/
lemma london_pair_atomic_basis_invariant (b c:OrthonormalBasis I ℝ E)
    (ψ:E→E→ℝ)(hψ:Differentiable ℝ (fun p:E×E=>ψ p.1 p.2)):
    londonPairAtomicForm μ b ψ=londonPairAtomicForm μ c ψ:=by
  have hL:∀z:E,Differentiable ℝ (fun x:E=>ψ x z):=by
    intro z
    exact hψ.comp (differentiable_id.prodMk (differentiable_const z))
  have hR:∀x:E,Differentiable ℝ (fun z:E=>ψ x z):=by
    intro x
    exact hψ.comp ((differentiable_const x).prodMk differentiable_id)
  have heLeft:∀x z:E,(∑j:I,londonPairSlopeL ψ x z (b j)^2)=(∑j:I,londonPairSlopeL ψ x z (c j)^2):=by
    intro x z
    change (∑j:I,londonAtomicSlope (fun w:E=>ψ w z) x (b j)^2)=(∑j:I,londonAtomicSlope (fun w:E=>ψ w z) x (c j)^2)
    rw [london_atomic_slope_parseval b _ x (hL z x),london_atomic_slope_parseval c _ x (hL z x)]
  have heRight:∀x z:E,(∑j:I,londonPairSlopeR ψ x z (b j)^2)=(∑j:I,londonPairSlopeR ψ x z (c j)^2):=by
    intro x z
    change (∑j:I,londonAtomicSlope (ψ x) z (b j)^2)=(∑j:I,londonAtomicSlope (ψ x) z (c j)^2)
    rw [london_atomic_slope_parseval b _ z (hR x z),london_atomic_slope_parseval c _ z (hR x z)]
  unfold londonPairAtomicForm
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  unfold londonPairLeftDensity londonPairRightDensity
  dsimp; rw [heLeft,heRight]

/-- Simultaneous rotation of the true pair wave preserves the actual
physical squared norm, physical two-site form and dipole-source
readout, preserving its C¹, parity and compact support. This allows
one near-optimizer for one orientation to be used uniformly. -/
theorem actual_london_c6_pair_rotation (b:OrthonormalBasis I ℝ E)
    (ψ:E→E→ℝ)(hψ:ContDiff ℝ 1 (fun p:E×E=>ψ p.1 p.2))
    (hLeft:∀x z:E,ψ (-x) z= -ψ x z)(hRight:∀x z:E,ψ x (-z)= -ψ x z)
    (L:ℝ)(hSuppL:∀x z:E,L≤‖x‖→ψ x z=0)(hSuppR:∀x z:E,L≤‖z‖→ψ x z=0)
    (u:E≃ₗᵢ[ℝ] E)(e:E):
    let η:=londonRotatePair u ψ
    ContDiff ℝ 1 (fun p:E×E=>η p.1 p.2) ∧
    (∀x z:E,η (-x) z= -η x z) ∧ (∀x z:E,η x (-z)= -η x z) ∧
    (∀x z:E,L≤‖x‖→η x z=0) ∧ (∀x z:E,L≤‖z‖→η x z=0) ∧
    (∫p:E×E,(η p.1 p.2)^2 ∂μ.prod μ)=(∫p:E×E,(ψ p.1 p.2)^2 ∂μ.prod μ) ∧
    londonPairAtomicForm μ b η=londonPairAtomicForm μ b ψ ∧
    (∫p:E×E,londonC6Source μ (u e) p*η p.1 p.2 ∂μ.prod μ)=
      ∫p:E×E,londonC6Source μ e p*ψ p.1 p.2 ∂μ.prod μ:=by
  intro η
  have hη:ContDiff ℝ 1 (fun p:E×E=>η p.1 p.2):=by
    unfold η londonRotatePair
    have hU:ContDiff ℝ 1 (fun p:E×E=>(u.symm p.1,u.symm p.2)):=(u.symm.contDiff.comp contDiff_fst).prodMk (u.symm.contDiff.comp contDiff_snd)
    exact hψ.comp hU
  have hp:=london_orthogonal_haar_preserves μ u
  let Q: (E×E)≃ᵐ(E×E):=u.toHomeomorph.toMeasurableEquiv.prodCongr u.toHomeomorph.toMeasurableEquiv
  have hQ:MeasurePreserving Q (μ.prod μ) (μ.prod μ):=hp.prod hp
  have hQA(p:E×E):Q p=(u p.1,u p.2):=rfl
  have hQη(p:E×E):η (Q p).1 (Q p).2=ψ p.1 p.2:=by simp [hQA,η,londonRotatePair]
  refine ⟨hη,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x z; simp [η,londonRotatePair,hLeft]
  · intro x z; simp [η,londonRotatePair,hRight]
  · intro x z H; exact hSuppL _ _ (by simpa only [u.symm.norm_map] using H)
  · intro x z H; exact hSuppR _ _ (by simpa only [u.symm.norm_map] using H)
  · have H:=hQ.integral_comp' (fun p:E×E=>(η p.1 p.2)^2)
    simp_rw [hQη] at H
    exact H.symm
  · unfold londonPairAtomicForm
    have H:=hQ.integral_comp' (fun p:E×E=>londonPairLeftDensity b η p.1 p.2+londonPairRightDensity b η p.1 p.2)
    have hDleft:∀p:E×E,londonPairLeftDensity b η (Q p).1 (Q p).2=londonPairLeftDensity (b.map u.symm) ψ p.1 p.2:=by
      intro p
      unfold londonPairLeftDensity
      simp_rw [hQA,η,(london_rotate_pair_slope u ψ p.1 p.2 _).1,u.norm_map,OrthonormalBasis.map_apply,
        londonRotatePair,u.symm_apply_apply]
    have hDright:∀p:E×E,londonPairRightDensity b η (Q p).1 (Q p).2=londonPairRightDensity (b.map u.symm) ψ p.1 p.2:=by
      intro p
      unfold londonPairRightDensity
      simp_rw [hQA,η,(london_rotate_pair_slope u ψ p.1 p.2 _).2,u.norm_map,OrthonormalBasis.map_apply,
        londonRotatePair,u.symm_apply_apply]
    simp_rw [hDleft,hDright] at H
    rw [←H]
    exact london_pair_atomic_basis_invariant μ (b.map u.symm) b ψ (hψ.differentiable (by norm_num))
  · have H:=hQ.integral_comp' (fun p:E×E=>londonC6Source μ (u e) p*η p.1 p.2)
    have hSrc:∀p:E×E,londonC6Source μ (u e) (Q p)=londonC6Source μ e p:=by
      intro p
      unfold londonC6Source londonDipoleAngular londonHydrogenOrbital londonHydrogenRaw
      simp [hQA,u.inner_map_map,u.norm_map]
    simp_rw [hSrc,hQη] at H
    exact H.symm

#print axioms actual_london_c6_pair_rotation
end
end LondonLower
