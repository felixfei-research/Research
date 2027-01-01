import RobinCapsuleNormalizedForms
noncomputable section
open Set Filter MeasureTheory Real Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2700000
theorem cap_integral_weight_bounds {X:Type*} [MeasurableSpace X] {μ:Measure X} {g w:X→ℝ} {l u:ℝ}
    (hg:Integrable g μ) (hw:Integrable (fun x=>w x*g x) μ)
    (h0:∀ᵐ x ∂μ,0≤g x) (hb:∀ᵐ x ∂μ,l≤w x ∧ w x≤u):
    l*(∫ x,g x ∂μ)≤(∫ x,w x*g x ∂μ) ∧ (∫ x,w x*g x ∂μ)≤u*(∫ x,g x ∂μ) := by
  rw [←integral_const_mul,←integral_const_mul]
  exact ⟨integral_mono_ae (hg.const_mul _) hw (by filter_upwards [h0,hb] with x h h';exact mul_le_mul_of_nonneg_right h'.1 h),
    integral_mono_ae hw (hg.const_mul _) (by filter_upwards [h0,hb] with x h h';exact mul_le_mul_of_nonneg_right h'.2 h)⟩
theorem cap_weighted_sandwich (d:ℕ) {D ε β:ℝ} (hε:0<ε) (hD:ε<D/2) (hβ:0≤β) (hη:ε*β≤1)
    {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    let K:=capsuleActualCentered d D ε hε hD
    let W:=capWeight (capTransverseIndices d) ε (ε*β)
    let g:=fun z=>W z*f z
    let hg:ContDiff ℝ 1 g:=((cap_weight_smooth _ _ _).of_le (by simp)).mul hf
    let M:=‖H1Mass K.region (H1SmoothValue K.region g hg)‖^2/ε^(d+1)
    let Q:=robinActualQ K β (H1SmoothValue K.region g hg)/ε^(d+1)-capShift d ε β*M
    exp (-(ε*β))*capNormMass d D ε f≤M ∧ M≤capNormMass d D ε f ∧
      exp (-(ε*β))*capNormForm d D ε β f-2*ε*β^3*M≤Q ∧
      Q≤(1+ε*β/(d+3))*capNormForm d D ε β f+2*ε*β^3*M := by
  dsimp only
  let K:=capsuleActualCentered d D ε hε hD
  let S:=capTransverseIndices d
  let W:=capWeight S ε (ε*β)
  let g:=fun z=>W z*f z
  let hg:ContDiff ℝ 1 g:=((cap_weight_smooth _ _ _).of_le (by simp)).mul hf
  let μ:=BulkMeasure K.region.carrier
  let σ:=surfaceMeasure K
  let c:=ε^(d+1)
  have hc:0<c:=pow_pos hε _
  let l:=exp (-(ε*β))
  let u:=1+ε*β/(d+3)
  let e:=2*ε*β^3
  let R:=capResidual S ε (ε*β)
  have hη':ε*β∈Icc (0:ℝ) 1:=⟨mul_nonneg hε.le hβ,hη⟩
  have hW:Continuous W:=(cap_weight_smooth _ _ _).continuous
  have hR:Continuous R:=by
    unfold R capResidual
    exact (continuous_finset_sum _ fun i hi=>partial_continuous ((cap_drift_smooth _ _ _ i).of_le (by simp)) i).neg.sub
      (continuous_finset_sum _ fun i hi=>(cap_drift_smooth _ _ _ i).continuous.pow 2)
  have hI (F:Ambient d→ℝ) (hF:Continuous F):Integrable F μ:=(cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet hF).integrable (by norm_num)
  have hJ (F:Ambient d→ℝ) (hF:Continuous F):Integrable F σ:=(surface_cont_memLp K hF).integrable (by norm_num)
  have hB:∀ᵐ z ∂μ,l≤W z^2 ∧ W z^2≤1:=by
    filter_upwards [ae_restrict_mem K.region.open_carrier.measurableSet] with z hz
    exact cap_weight_sq_bounds d hε hD hη' (subset_closure hz)
  let F:=fun z=>f z^2
  let G:=gradientSq f
  have hF:Continuous F:=hf.continuous.pow 2
  have hG:Continuous G:=gradient_sq_continuous hf
  have hM:=cap_integral_weight_bounds (hI F hF) (hI _ ((hW.pow 2).mul hF)) (ae_of_all _ fun _=>sq_nonneg _) hB
  have hA:=cap_integral_weight_bounds (hI G hG) (hI _ ((hW.pow 2).mul hG)) (ae_of_all _ (gradient_sq_nonneg f)) hB
  let V:=fun z=>W z^2*f z^2
  have hV:Continuous V:=(hW.pow 2).mul hF
  have hR' : ∀ᵐ z ∂μ,-e≤R z-capShift d ε β ∧ R z-capShift d ε β≤e:=by
    filter_upwards [ae_restrict_mem K.region.open_carrier.measurableSet] with z hz
    exact abs_le.mp (cap_shifted_residual_abs_bound d hε hD hη' (subset_closure hz))
  have hErr:=cap_integral_weight_bounds (hI V hV) (hI _ ((hR.sub continuous_const).mul hV)) (ae_of_all _ fun _=>mul_nonneg (sq_nonneg _) (sq_nonneg _)) hR'
  have hN:Continuous (capsuleNormal d D ε):=by
    unfold capsuleNormal capsuleClamp onAxis
    have hh:Continuous (capsuleAxial d):=(capCoordinate (0:Fin (d+2))).continuous
    have H:Continuous (fun x:ℝ=>EuclideanSpace.single (0:Fin (d+2)) x):=by
      rw [show (fun x:ℝ=>EuclideanSpace.single (0:Fin (d+2)) x)=(fun x:ℝ=>x•EuclideanSpace.single 0 1) by funext x;ext i;by_cases hi:i=0 <;> simp [EuclideanSpace.single_apply,PiLp.smul_apply,hi]]
      exact continuous_id.smul continuous_const
    exact continuous_const.smul (continuous_id.sub (H.comp (continuous_const.max (hh.min continuous_const))))
  have hS:Continuous (capRadialSq S ε):=by unfold capRadialSq;fun_prop
  let B:=fun z=>β*(capsuleNormal d D ε z 0)^2*f z^2
  let P:=fun z=>(1+ε*β*capRadialSq S ε z/(d+3))*W z^2
  have hBc:Continuous B:=(continuous_const.mul (((capCoordinate (0:Fin (d+2))).continuous.comp hN).pow 2)).mul hF
  have hPc:Continuous P:=((continuous_const.add ((continuous_const.mul hS).div_const _)).mul (hW.pow 2))
  have hPB:∀ᵐ z ∂σ,l≤P z ∧ P z≤u:=by
    filter_upwards [radial_surface_supported K] with z hz
    have hs:=cap_radial_sq_closure d hε hD (frontier_subset_closure hz)
    have hw:=cap_weight_sq_bounds d hε hD hη' (frontier_subset_closure hz)
    have h0:0≤ε*β*capRadialSq S ε z/(d+3):=div_nonneg (mul_nonneg hη'.1 hs.1) (by positivity)
    have h1:ε*β*capRadialSq S ε z/(d+3)≤ε*β/(d+3):=div_le_div_of_nonneg_right (mul_le_of_le_one_right hη'.1 hs.2) (by positivity)
    change l≤P z ∧ P z≤u
    unfold P u
    exact ⟨hw.1.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith)),(mul_le_of_le_one_right (by linarith) hw.2).trans (by linarith [h1])⟩
  have hBnd:=cap_integral_weight_bounds (hJ B hBc) (hJ _ (hPc.mul hBc))
    (ae_of_all _ fun z=>mul_nonneg (mul_nonneg hβ (sq_nonneg _)) (sq_nonneg _)) hPB
  have hMass:‖H1Mass K.region (H1SmoothValue K.region g hg)‖^2=∫ z,V z ∂μ:=by
    rw [cap_smooth_mass]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by unfold V g;ring
  have hQ:robinActualQ K β (H1SmoothValue K.region g hg)-capShift d ε β*(∫ z,V z ∂μ)=
      (∫ z,W z^2*G z ∂μ)+(∫ z,(R z-capShift d ε β)*V z ∂μ)+(∫ z,P z*B z ∂σ):=by
    rw [cap_weighted_form d hε hD hf]
    dsimp only [G]
    have E1:(∫ z,capResidual S ε (ε*β) z*W z^2*f z^2 ∂μ)=∫ z,R z*V z ∂μ:=by
      apply integral_congr_ae;exact ae_of_all _ fun z=>by unfold R V;ring
    have E2:(∫ z,β*(capsuleNormal d D ε z 0)^2*(1+ε*β*capRadialSq S ε z/(d+3))*W z^2*f z^2 ∂σ)=∫ z,P z*B z ∂σ:=by
      apply integral_congr_ae;exact ae_of_all _ fun z=>by unfold P B;ring
    rw [E1,E2,show (fun z=>(R z-capShift d ε β)*V z)=(fun z=>R z*V z-capShift d ε β*V z) from funext (fun z=>by ring),
      integral_sub (hI _ (hR.mul hV)) (hI V hV |>.const_mul _),integral_const_mul]
    ring
  have hEnd:(∫ z,B z ∂σ)=β*c*capEndMass d D ε f:=by
    unfold B
    simp_rw [mul_assoc β]
    rw [integral_const_mul,cap_projected_boundary d hε hD (hf.pow 2)]
    rfl
  have hGrad:(∫ z,G z ∂μ)=c*capNormGrad d D ε f:=by
    unfold capNormGrad
    rw [mul_div_cancel₀ _ hc.ne']
    rfl
  have hUnMass:(∫ z,F z ∂μ)=c*capNormMass d D ε f:=by
    unfold capNormMass
    rw [mul_div_cancel₀ _ hc.ne']
    rfl
  rw [hUnMass] at hM
  rw [hGrad] at hA
  rw [hEnd] at hBnd
  have hG0:0≤∫ z,G z ∂μ:=integral_nonneg (gradient_sq_nonneg f)
  have hu:1≤u:=le_add_of_nonneg_right (div_nonneg hη'.1 (by positivity))
  have hA1: (∫ z,W z^2*G z ∂μ)≤u*(c*capNormGrad d D ε f):=hA.2.trans (by rw [←hGrad];simpa only [one_mul] using le_mul_of_one_le_left hG0 hu)
  change l*capNormMass d D ε f≤‖H1Mass K.region (H1SmoothValue K.region g hg)‖^2/c ∧ _≤_ ∧ _≤_ ∧ _≤_
  rw [hMass]
  refine ⟨(le_div_iff₀ hc).2 (by simpa only [V,F,mul_assoc,mul_comm (capNormMass d D ε f) c] using hM.1), (div_le_iff₀ hc).2 (by simpa only [V,F,one_mul,mul_comm] using hM.2),?_,?_⟩
  · change l*capNormForm d D ε β f-e*((∫ z,V z ∂μ)/c)≤robinActualQ K β (H1SmoothValue K.region g hg)/c-capShift d ε β*((∫ z,V z ∂μ)/c)
    rw [show capShift d ε β*((∫ z,V z ∂μ)/c)=(capShift d ε β*(∫ z,V z ∂μ))/c by ring,div_sub_div_same,hQ]
    apply (le_div_iff₀ hc).2
    have HH:((l*capNormForm d D ε β f-e*((∫ z,V z ∂μ)/c))*c)=l*(c*capNormGrad d D ε f)+(-e)*(∫ z,V z ∂μ)+l*(β*c*capEndMass d D ε f):=by unfold capNormForm;field_simp [hc.ne'];ring
    rw [HH]
    exact add_le_add (add_le_add hA.1 hErr.1) hBnd.1
  · change robinActualQ K β (H1SmoothValue K.region g hg)/c-capShift d ε β*((∫ z,V z ∂μ)/c)≤u*capNormForm d D ε β f+e*((∫ z,V z ∂μ)/c)
    rw [show capShift d ε β*((∫ z,V z ∂μ)/c)=(capShift d ε β*(∫ z,V z ∂μ))/c by ring,div_sub_div_same,hQ]
    apply (div_le_iff₀ hc).2
    have HH:((u*capNormForm d D ε β f+e*((∫ z,V z ∂μ)/c))*c)=u*(c*capNormGrad d D ε f)+e*(∫ z,V z ∂μ)+u*(β*c*capEndMass d D ε f):=by unfold capNormForm;field_simp [hc.ne'];ring
    rw [HH]
    exact add_le_add (add_le_add hA1 hErr.2) hBnd.2
#print axioms cap_integral_weight_bounds
#print axioms cap_weighted_sandwich
end RobinFull
