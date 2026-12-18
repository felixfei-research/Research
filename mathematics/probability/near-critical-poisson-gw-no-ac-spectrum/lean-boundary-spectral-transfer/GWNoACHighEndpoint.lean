import GWNoACActualHighGap

open scoped ENNReal
open MeasureTheory Function
noncomputable section
namespace GWNoAC
set_option maxHeartbeats 1200000

variable {T S : Upper ≃ᵐ Upper}

theorem pullL2_trans (hT : MeasurePreserving T hyperbolicArea hyperbolicArea)
    (hS : MeasurePreserving S hyperbolicArea hyperbolicArea) (f : HyperbolicL2) :
    pullL2 (T.trans S) (hS.comp hT) f = pullL2 T hT (pullL2 S hS f) := by
  apply Lp.ext
  filter_upwards [pullL2_apply (T.trans S) (hS.comp hT) f,pullL2_apply T hT (pullL2 S hS f),
    hT.quasiMeasurePreserving.ae (pullL2_apply S hS f)] with x h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃).symm

theorem pullL2_norm_conjugate (T K : Upper ≃ᵐ Upper)
    (hT : MeasurePreserving T hyperbolicArea hyperbolicArea)
    (hK : MeasurePreserving K hyperbolicArea hyperbolicArea)
    (f : HyperbolicL2) :
    ‖f-pullL2 T hT f‖=
      ‖pullL2 K.symm (MeasurePreserving.symm K hK) f -
        pullL2 (K.symm.trans (T.trans K)) ((hK.comp hT).comp (MeasurePreserving.symm K hK))
          (pullL2 K.symm (MeasurePreserving.symm K hK) f)‖ := by
  let hKi := MeasurePreserving.symm K hK
  rw [pullL2_trans (T:=K.symm) (S:=T.trans K) hKi (hK.comp hT),
      pullL2_trans (T:=T) (S:=K) hT hK]
  let P := pullL2 K hK
  let Q := pullL2 T hT
  change ‖f-Q f‖ = ‖P.symm f-P.symm (Q (P (P.symm f)))‖
  rw [P.apply_symm_apply,←map_sub]
  exact (P.symm.norm_map _).symm

theorem cube_area (E : ℝ) : MeasurePreserving (gCube E) hyperbolicArea hyperbolicArea :=
  ((moebius_area E).comp (moebius_area E)).comp (moebius_area E)

theorem reverse_cube_eq (E : ℝ) : reverseCube E=(gCube E).symm := by ext z <;> rfl

theorem reverse_cube_area (E : ℝ) : MeasurePreserving (reverseCube E) hyperbolicArea hyperbolicArea := by
  rw [reverse_cube_eq]
  exact MeasurePreserving.symm _ (cube_area E)

theorem relative_cube_area (E : ℝ) : MeasurePreserving (relativeCube E) hyperbolicArea hyperbolicArea :=
  ((reverse_cube_area E).comp (shift_area (-1/E))).comp (cube_area E)

theorem calibration_area (c d : ℝ) (hc : c≠0) :
    MeasurePreserving (calibrate c d hc) hyperbolicArea hyperbolicArea :=
  (dilate_area _ (abs_pos.mpr hc)).comp (shift_area _)

theorem high_actual_defects (E : ℝ) (hE : 4≤|E|) (f : HyperbolicL2) :
    (4-2*Real.sqrt 3)*‖f‖^2 ≤
    ‖f-pullL2 (shiftU (-1/E)) (shift_area (-1/E)) f‖^2 +
    ‖f-pullL2 (relativeCube E) (relative_cube_area E) f‖^2 := by
  let A := gCubeM E
  let t : ℝ := -1/E
  obtain ⟨hc,hp,hq,hS,hR⟩ := normalized_actual_maps E hE
  let K := calibrate A.c A.d hc
  let hK := calibration_area A.c A.d hc
  let F := pullL2 K.symm (MeasurePreserving.symm K hK) f
  have h := hyp_signed_shear_gap _ _ hp hq F
  have hs := pullL2_norm_conjugate (shiftU t) K (shift_area t) hK f
  have hr := pullL2_norm_conjugate (relativeCube E) K (relative_cube_area E) hK f
  have hcalc (T S : Upper ≃ᵐ Upper) (eq : T=S)
      (hT : MeasurePreserving T hyperbolicArea hyperbolicArea)
      (hS : MeasurePreserving S hyperbolicArea hyperbolicArea) : pullL2 T hT F = pullL2 S hS F := by
    subst S; rfl
  rw [hcalc _ _ hS ((hK.comp (shift_area t)).comp (MeasurePreserving.symm K hK)) (shift_area _)] at hs
  rw [hcalc _ _ hR ((hK.comp (relative_cube_area E)).comp (MeasurePreserving.symm K hK)) (lower_area _)] at hr
  rw [← hs,← hr] at h
  simpa only [F,LinearIsometryEquiv.norm_map,t] using h

def T_g (E : ℝ) : HyperbolicL2 ≃ₗᵢ[ℝ] HyperbolicL2 :=
  pullL2 (moebiusU E).symm (MeasurePreserving.symm _ (moebius_area E))

def T_h (E : ℝ) : HyperbolicL2 ≃ₗᵢ[ℝ] HyperbolicL2 :=
  pullL2 (shiftU (-1/E)).symm (MeasurePreserving.symm _ (shift_area (-1/E)))

theorem gCube_pull (E : ℝ) (f : HyperbolicL2) : (T_g E)^[3] f =
    pullL2 (reverseCube E) (reverse_cube_area E) f := by
  simp only [reverseCube,Function.iterate_succ_apply',Function.iterate_zero_apply,T_g]
  let M := (moebiusU E).symm
  let hM := MeasurePreserving.symm (moebiusU E) (moebius_area E)
  rw [pullL2_trans (T:=M) (S:=M.trans M) hM (hM.comp hM),
    pullL2_trans (T:=M) (S:=M) hM hM]

theorem relative_defect_transport (K S : Upper ≃ᵐ Upper)
    (mk : MeasurePreserving K hyperbolicArea hyperbolicArea)
    (ms : MeasurePreserving S hyperbolicArea hyperbolicArea)
    (f : HyperbolicL2) :
    let mki := MeasurePreserving.symm K mk
    let x := pullL2 K.symm mki f
    ‖x-pullL2 S ms x‖ =
      ‖f-pullL2 (K.trans (S.trans K.symm)) ((mki.comp ms).comp mk) f‖ := by
  dsimp only
  let mki := MeasurePreserving.symm K mk
  let x := pullL2 K.symm mki f
  let G := pullL2 K mk
  have hx : G x=f := by change G (pullL2 K.symm mki f)=f; rw [pullL2_symm K mk]; exact G.apply_symm_apply f
  have t1 := pullL2_trans (T:=S) (S:=K.symm) ms mki f
  have t2 := pullL2_trans (T:=K) (S:=S.trans K.symm) mk (mki.comp ms) f
  have hT :
      pullL2 (K.trans (S.trans K.symm)) ((mki.comp ms).comp mk) f =
        G (pullL2 S ms x) :=
    t2.trans (congrArg G t1)
  have hi := G.norm_map (x-pullL2 S ms x)
  rw [map_sub,hx,←hT] at hi
  exact hi.symm

theorem pullL2_eq_of_eq (A B : Upper ≃ᵐ Upper) (h : A=B)
    (ma : MeasurePreserving A hyperbolicArea hyperbolicArea)
    (mb : MeasurePreserving B hyperbolicArea hyperbolicArea) (f : HyperbolicL2) :
    pullL2 A ma f=pullL2 B mb f := by
  subst B
  rfl

theorem actual_high_energy_gap (E : ℝ) (hE : 4≤|E|) (f : HyperbolicL2) :
    (4-2*Real.sqrt 3)*‖f‖^2 ≤ ‖f-T_h E f‖^2 +
      ‖(T_g E)^[3] f-T_h E ((T_g E)^[3] f)‖^2 := by
  let K := gCube E
  let S := shiftU (-1/E)
  let mk := cube_area E
  let ms := shift_area (-1/E)
  let mki := MeasurePreserving.symm K mk
  let x := pullL2 K.symm mki f
  have hx : (T_g E)^[3] f = x :=
    (gCube_pull E f).trans (pullL2_eq_of_eq _ _ (reverse_cube_eq E) _ _ f)
  have he : K.trans (S.trans K.symm)=relativeCube E := by
    unfold K S relativeCube
    rw [reverse_cube_eq]
  have ht : ‖x-pullL2 S ms x‖ =
       ‖f-pullL2 (relativeCube E) (relative_cube_area E) f‖ :=
    (relative_defect_transport K S mk ms f).trans
      (congrArg (fun w => ‖f-w‖) (pullL2_eq_of_eq _ _ he _ _ f))
  have h₁ : ‖f-T_h E f‖ = ‖f-pullL2 S ms f‖ := pullL2_symm_defect S ms f
  have h₂ : ‖x-T_h E x‖ = ‖x-pullL2 S ms x‖ := pullL2_symm_defect S ms x
  rw [hx,h₁,h₂,ht]
  exact high_actual_defects E hE f

#print axioms actual_high_energy_gap
end GWNoAC
