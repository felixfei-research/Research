import NeutralFrohlichActualRadialWeakDivergence

/-! The singular weak identity has individually integrable scalar and
vector test pairings, not merely an integral totalized at zero. The
physical fixed unit cutoff is specialized without free hypotheses. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators RealInnerProductSpace
namespace NeutralFrohlichGram

theorem actual_radial_weak_pairing (χ:ℝ→ℝ) (hχ:ContDiff ℝ 1 χ)
    (hcut:∀ t>(1/4:ℝ),χ t=0) (hχb:∀ t,|χ t|≤1)
    (D:ℝ) (hD:0≤D) (hDb:∀ t,|deriv χ t|≤D)
    (φ:PhysSpace→ℝ) (hφ:ContDiff ℝ 1 φ):
    Integrable (fun x=>φ x*unitRadialShort χ x) volume ∧
    (∀ l,Integrable (fun x=>unitRadialH χ l x*fderiv ℝ φ x (physBasis l)) volume) ∧
    (∫ x,φ x*unitRadialShort χ x) =
      -(∑ l,∫ x,unitRadialH χ l x*fderiv ℝ φ x (physBasis l)) := by
  obtain ⟨C,hC,hCb⟩:=radial_test_bound φ hφ
  have hc:0≤coulombPrefactor:=by unfold coulombPrefactor;positivity
  have hne : ∀ᵐ x:PhysSpace ∂volume,x≠0 := by rw [ae_iff];simp
  have hh (x:PhysSpace) (hx:x≠0) (l:Fin 3): |unitRadialH χ l x|≤coulombPrefactor*radialCoreMajorant x :=
    le_of_tendsto ((regularized_radial_H_tendsto χ l x hx).abs)
      (Eventually.of_forall fun n=>regularized_radial_H_dominated _ (radial_eps_pos n) χ hcut hχb l x hx)
  have hs (x:PhysSpace) (hx:x≠0): |unitRadialShort χ x|≤coulombPrefactor*(3+2*D)*radialCoreMajorant x :=
    le_of_tendsto ((regularized_radial_div_tendsto χ x hx).abs)
      (Eventually.of_forall fun n=>regularized_radial_div_dominated _ (radial_eps_pos n) χ hcut hχb D hD hDb x hx)
  have h1:Integrable (fun x=>φ x*unitRadialShort χ x) volume := by
    apply (radial_core_majorant_integrable.const_mul (C*coulombPrefactor*(3+2*D))).mono'
      (hφ.continuous.measurable.mul (unit_radial_short_measurable χ hχ)).aestronglyMeasurable
    filter_upwards [hne] with x hx
    rw [Real.norm_eq_abs,abs_mul]
    by_cases hr:‖x‖≤1
    · have h:=mul_le_mul (hCb x hr).1 (hs x hx) (abs_nonneg _) (by positivity)
      exact h.trans_eq (by ring)
    · have hR:1≤‖x‖:=le_of_lt (lt_of_not_ge hr)
      rw [unit_radial_short_exterior_zero χ hcut x hR,abs_zero,mul_zero]
      exact mul_nonneg (by positivity) (radial_core_majorant_nonneg x)
  have h2(l:Fin 3):Integrable (fun x=>unitRadialH χ l x*fderiv ℝ φ x (physBasis l)) volume := by
    apply (radial_core_majorant_integrable.const_mul (C*coulombPrefactor)).mono'
      ((unit_radial_H_measurable χ hχ l).mul
        (((contDiff_one_iff_fderiv.mp hφ).2).clm_apply continuous_const).measurable).aestronglyMeasurable
    filter_upwards [hne] with x hx
    rw [Real.norm_eq_abs,abs_mul]
    by_cases hr:‖x‖≤1
    · have h:=mul_le_mul (hh x hx l) ((hCb x hr).2 l) (abs_nonneg _) (mul_nonneg hc (radial_core_majorant_nonneg x))
      exact h.trans_eq (by ring)
    · have hR:1≤‖x‖:=le_of_lt (lt_of_not_ge hr)
      rw [unit_radial_H_exterior_zero χ hcut l x hR,abs_zero,zero_mul]
      exact mul_nonneg (by positivity) (radial_core_majorant_nonneg x)
  refine ⟨h1,h2,?_⟩
  have h:=actual_radial_weak_divergence χ hχ hcut hχb D hD hDb φ hφ
  unfold singularWeakIntegrand at h
  rw [integral_add h1 (integrable_finset_sum _ (fun l _=>h2 l)),integral_finset_sum _ (fun l _=>h2 l)] at h
  linarith

theorem actual_fixed_radial_weak_pairing (φ:PhysSpace→ℝ) (hφ:ContDiff ℝ 1 φ):
    Integrable (fun x=>φ x*fixedRadialShort x) volume ∧
    (∀ l,Integrable (fun x=>fixedRadialH l x*fderiv ℝ φ x (physBasis l)) volume) ∧
    (∫ x,φ x*fixedRadialShort x) =
      -(∑ l,∫ x,fixedRadialH l x*fderiv ℝ φ x (physBasis l)) := by
  obtain ⟨hχ,_,hright,hχb,hD,hDb⟩:=actual_unit_cutoff_properties
  exact actual_radial_weak_pairing _ hχ hright hχb _ hD hDb φ hφ

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_radial_weak_pairing
#print axioms NeutralFrohlichGram.actual_fixed_radial_weak_pairing
