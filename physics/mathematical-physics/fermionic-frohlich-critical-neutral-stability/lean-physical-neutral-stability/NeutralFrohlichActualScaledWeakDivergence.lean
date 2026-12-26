import NeutralFrohlichActualRadialWeakPairing

/-! Transfer the genuine fixed-unit weak divergence to every
translated physical short field at any positive radius; both
pairings are separately integrable and all dilation factors exact. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace NeutralFrohlichGram

def radialAffine (R:ℝ) (a z:PhysSpace):PhysSpace:=a+R•z

lemma radial_affine_inverse (R:ℝ) (hR:0<R) (a y:PhysSpace) :
    radialAffine R a (R⁻¹ • (y-a))=y := by
  unfold radialAffine
  rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
  abel

lemma radial_affine_fderiv (R:ℝ) (a z:PhysSpace) (φ:PhysSpace→ℝ) (hφ:ContDiff ℝ 1 φ) (v:PhysSpace):
    fderiv ℝ (φ ∘ radialAffine R a) z v = R*fderiv ℝ φ (radialAffine R a z) v := by
  have hA : HasFDerivAt (radialAffine R a) (R • ContinuousLinearMap.id ℝ PhysSpace) z :=
    ((ContinuousLinearMap.id ℝ PhysSpace).hasFDerivAt.const_smul R).const_add a
  have h := ((hφ.differentiable le_rfl _).hasFDerivAt.comp z hA).fderiv
  rw [h]
  simp [smul_eq_mul]

theorem actual_scaled_fixed_radial_weak_pairing (R:ℝ) (hR:0<R) (a:PhysSpace)
    (φ:PhysSpace→ℝ) (hφ:ContDiff ℝ 1 φ) :
    let sr:=scaledShortProfile R ((R⁻¹)^2) fixedRadialShort a
    let hr (l:Fin 3):=scaledShortProfile R R⁻¹ (fixedRadialH l) a
    Integrable (fun y=>φ y*sr y) volume ∧
    (∀ l,Integrable (fun y=>hr l y*fderiv ℝ φ y (physBasis l)) volume) ∧
    (∫ y,φ y*sr y) = -(∑ l,∫ y,hr l y*fderiv ℝ φ y (physBasis l)) := by
  dsimp only
  let Φ:=φ ∘ radialAffine R a
  have hΦ : ContDiff ℝ 1 Φ := hφ.comp (by unfold radialAffine;fun_prop)
  obtain ⟨h1,h2,h3⟩:=actual_fixed_radial_weak_pairing Φ hΦ
  let S (z:PhysSpace):=Φ z*fixedRadialShort z
  let P (l:Fin 3) (z:PhysSpace):=fixedRadialH l z*fderiv ℝ Φ z (physBasis l)
  have hs (y:PhysSpace):φ y*scaledShortProfile R ((R⁻¹)^2) fixedRadialShort a y =
      (R⁻¹)^2*S (R⁻¹ • (y-a)) := by
    unfold S Φ scaledShortProfile
    simp only [Function.comp_apply]
    rw [radial_affine_inverse R hR a y]
    ring
  have hp (l:Fin 3) (y:PhysSpace):scaledShortProfile R R⁻¹ (fixedRadialH l) a y*fderiv ℝ φ y (physBasis l)=
      (R⁻¹)^2*P l (R⁻¹ • (y-a)) := by
    unfold P Φ scaledShortProfile
    rw [radial_affine_fderiv R a _ φ hφ,radial_affine_inverse R hR a y]
    field_simp [hR.ne']
  refine ⟨?_,?_,?_⟩
  · simp_rw [hs]
    exact (translated_physical_scale_integrable R hR S h1 a).const_mul _
  · intro l
    simp_rw [hp]
    exact (translated_physical_scale_integrable R hR (P l) (h2 l) a).const_mul _
  · simp_rw [hs,hp,integral_const_mul,translated_physical_scale_integral R hR]
    have hc:(R⁻¹)^2*R^3=R:=by field_simp [hR.ne']
    simp only [←mul_assoc,hc,←Finset.mul_sum]
    change R*(∫ z,S z)=-(R*∑ l,∫ z,P l z)
    change (∫ z,S z)=-(∑ l,∫ z,P l z) at h3
    rw [h3]
    ring

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.radial_affine_fderiv
#print axioms NeutralFrohlichGram.actual_scaled_fixed_radial_weak_pairing
