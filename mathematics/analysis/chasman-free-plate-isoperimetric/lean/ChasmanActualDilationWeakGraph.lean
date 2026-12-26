import ChasmanActualDilationMeasure

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 2400000

lemma plate_partial_dilation {d:ℕ}(a:ℝ){φ:(Fin d→ℝ)→ℝ}
    (hφ:ContDiff ℝ 1 φ)(j:Fin d)(x:Fin d→ℝ):
    platePartial (fun y=>φ (a•y)) j x=a*platePartial φ j (a•x):=by
  let X:=Fin d→ℝ
  have h1:HasFDerivAt (fun y:X=>a•y) (a•ContinuousLinearMap.id ℝ X) x:=
    (hasFDerivAt_id (𝕜:=ℝ) x).const_smul a
  have h2:HasFDerivAt φ (fderiv ℝ φ (a•x)) (a•x):=((hφ.differentiable le_rfl) _).hasFDerivAt
  have h3:HasFDerivAt (fun y:X=>φ (a•y)) ((fderiv ℝ φ (a•x)).comp (a•ContinuousLinearMap.id ℝ X)) x:=
    h2.comp x h1
  unfold platePartial
  rw [h3.fderiv]
  simp [smul_eq_mul]

lemma plate_weak_partial_const_mul {d:ℕ}{Ω:Set (Fin d→ℝ)}{j:Fin d}
    {F G:(Fin d→ℝ)→ℝ}(hW:PlateWeakPartialOn Ω j F G)(a:ℝ):
    PlateWeakPartialOn Ω j (fun x=>a*F x) (fun x=>a*G x):=by
  intro φ hφ hφS hφΩ
  have H:=hW φ hφ hφS hφΩ
  simp_rw [mul_assoc,integral_const_mul]
  rw [H,mul_neg]

/-- Actual distributional derivative transformation under a positive
change of length scale. The inverse-transformed test is compact,
C¹, and supported in the original domain. -/
theorem plate_weak_partial_dilation {d:ℕ}{a:ℝ}(ha:0<a){Ω:Set (Fin d→ℝ)}
    (hΩ:MeasurableSet Ω)(j:Fin d){F G:(Fin d→ℝ)→ℝ}
    (hW:PlateWeakPartialOn Ω j F G):
    PlateWeakPartialOn (plateScaledDomain a Ω) j
      (fun x=>F (a•x)) (fun x=>a*G (a•x)) := by
  intro φ hφ hφS hφΩ
  let e:=plateDilationHomeomorph d ha
  let ψ:=fun y:(Fin d→ℝ)=>φ (a⁻¹•y)
  have hψ:ContDiff ℝ 1 ψ:=hφ.comp (contDiff_const.smul contDiff_id)
  have he:ψ=φ∘e.symm:=by funext y;rw [Function.comp_apply,plate_dilation_symm_apply]
  have hψS:HasCompactSupport ψ:=by rw [he];exact hφS.comp_homeomorph e.symm
  have hψΩ:tsupport ψ⊆Ω:=by
    rw [he,tsupport,Function.support_comp_eq_preimage,←e.symm.preimage_closure]
    intro y hy
    change e.symm y∈tsupport φ at hy
    have H:=hφΩ hy
    change a•(e.symm y)∈Ω at H
    rw [←plate_dilation_apply ha,e.apply_symm_apply] at H
    exact H
  have hψE(x:Fin d→ℝ):ψ (a•x)=φ x:=by
    change φ (a⁻¹•(a•x))=φ x
    rw [smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
  have hψD(x:Fin d→ℝ):platePartial φ j x=a*platePartial ψ j (a•x):=by
    have H:=plate_partial_dilation a⁻¹ hφ j (a•x)
    change platePartial ψ j (a•x)=a⁻¹*platePartial φ j (a⁻¹•(a•x)) at H
    rw [smul_smul,inv_mul_cancel₀ ha.ne',one_smul] at H
    rw [H,←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
  have W:=hW ψ hψ hψS hψΩ
  have EL:(fun x=>F (a•x)*platePartial φ j x)=
      (fun x=>a*(F (a•x)*platePartial ψ j (a•x))):=by
    funext x;rw [hψD];ring
  have ER:(fun x=>a*G (a•x)*φ x)=
      (fun x=>a*(G (a•x)*ψ (a•x))):=by
    funext x;rw [hψE];ring
  rw [EL,ER,integral_const_mul,integral_const_mul,
    plate_dilation_integral ha hΩ (fun y=>F y*platePartial ψ j y),
    plate_dilation_integral ha hΩ (fun y=>G y*ψ y),W]
  ring

/-- Pullback of true weak H² under an arbitrary dilation, with exactly
the ordinary first and second derivative powers of the scaling factor. -/
theorem plate_weakH2_dilation {d:ℕ}{a:ℝ}(ha:0<a){Ω:Set (Fin d→ℝ)}
    (hΩ:MeasurableSet Ω){F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}
    {H:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (hH:PlateWeakH2 Ω F G H):
    PlateWeakH2 (plateScaledDomain a Ω) (fun x=>F (a•x))
      (fun j x=>a*G j (a•x)) (fun j k x=>a^2*H j k (a•x)) := by
  refine ⟨plate_dilation_memLp ha hΩ hH.1,?_,?_,?_,?_⟩
  · intro j
    exact (plate_dilation_memLp ha hΩ (hH.2.1 j)).const_mul _
  · intro j k
    exact (plate_dilation_memLp ha hΩ (hH.2.2.1 j k)).const_mul _
  · intro j
    exact plate_weak_partial_dilation ha hΩ j (hH.2.2.2.1 j)
  · intro j k
    have W:=plate_weak_partial_const_mul (plate_weak_partial_dilation ha hΩ k (hH.2.2.2.2 j k)) a
    convert W using 1
    funext x;ring

#print axioms plate_weak_partial_dilation
#print axioms plate_weakH2_dilation
end
end ChasmanFreePlate
