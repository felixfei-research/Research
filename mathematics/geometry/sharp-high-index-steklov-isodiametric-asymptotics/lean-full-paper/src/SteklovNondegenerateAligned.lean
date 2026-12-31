import SteklovPerimeterMeshApprox
import SteklovMeshLengthConvergence
import SteklovActualClassicalFamily
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
namespace SharpSteklov
set_option maxHeartbeats 3000000

theorem steklov_convergent_width_lower (K : ℕ→DiameterAlignedBody) (L : DiameterAlignedBody)
    (hD : Tendsto (fun n=>hausdorffDist (K n).carrier L.carrier) atTop (𝓝 0)) :
    ∃ H : ℝ,0<H ∧ ∀ᶠ n in atTop,H≤(K n).actualMaximumWidth := by
  obtain ⟨x,hx,hW,_,hTrim,_,_⟩:=L.width_trimmed_positive_and_lip (1/4) (by norm_num)
  have hPositive : 0<L.width (1/2) := (mul_pos (by norm_num : (0:ℝ)<1/4) hW).trans_le
    (hTrim (1/2) (by norm_num))
  have hU:=steklov_roof_hausdorff_tendsto K L hD (x:=1/2) (by norm_num)
  have hD' := steklov_mirrored_hausdorff_tendsto K L hD
  have hL:=steklov_roof_hausdorff_tendsto (fun n=>(K n).actualMirroredBody) L.actualMirroredBody hD' (x:=1/2) (by norm_num)
  have hWlim : Tendsto (fun n=>(K n).width (1/2)) atTop (𝓝 (L.width (1/2))) := by
    have H := hU.add hL
    have E (Q : DiameterAlignedBody) : Q.roof (1/2)+Q.actualMirroredBody.roof (1/2)=Q.width (1/2) := by
      rw [Q.actual_mirrored_roof_eq (show (1/2:ℝ)∈Icc 0 1 by norm_num)]
      rfl
    simpa only [E] using H
  refine ⟨L.width (1/2)/2,by positivity,?_⟩
  filter_upwards [(tendsto_order.1 hWlim).1 (L.width (1/2)/2) (by linarith)] with n hn
  exact hn.le.trans ((K n).width_le_actualMaximumWidth (show (1/2:ℝ)∈Icc 0 1 by norm_num))

theorem steklov_perimeter_mesh_for_slope (L : DiameterAlignedBody) {B : ℝ}
    (hB : Real.pi/steklovPerimeter L.carrier<B) :
    ∃ C : SteklovWindowMesh,∃ h : C.η≤1/8,∃ A : ℝ,
      0<A ∧ Real.pi*(1+8*(C.widen h).η)<A*B ∧ A<C.length L+C.length L.actualMirroredBody := by
  let P:=steklovPerimeter L.carrier
  have hP : 0<P:=steklov_perimeter_pos L
  have hBp : 0<B:=(div_pos Real.pi_pos hP).trans hB
  let q:=Real.pi/B
  have hq : 0<q:=div_pos Real.pi_pos hBp
  have hqP : q<P := (div_lt_iff₀ hBp).2 (by have H:=(div_lt_iff₀ hP).mp hB; nlinarith only [H])
  let η:=min (1/16:ℝ) ((P-q)/(100*(1+q)))
  have hη : 0<η:=lt_min (by norm_num) (div_pos (sub_pos.mpr hqP) (by positivity))
  have hη' : η≤1/8:=(min_le_left _ _).trans (by norm_num)
  have hSmall : η*(100*(1+q))≤P-q :=
    (le_div_iff₀ (by positivity : 0<100*(1+q))).mp (min_le_right _ _)
  have hFactor : (1+16*η)*(1+2*η)*q<P := by
    have Hη : η^2≤η/8 := by nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hη')]
    have H1 := mul_le_mul_of_nonneg_right Hη hq.le
    nlinarith only [H1,hSmall,hη,hq]
  let A:=((1+16*η)*q+P/(1+2*η))/2
  have hDen : 0<1+2*η:=by positivity
  have hMid : (1+16*η)*q<P/(1+2*η) := (lt_div_iff₀ hDen).2 (by nlinarith only [hFactor])
  have hA0 : 0<A:=by dsimp [A];positivity
  have hA1 : (1+16*η)*q<A:=by dsimp [A];linarith
  have hA2 : A*(1+2*η)<P := (lt_div_iff₀ hDen).mp (by dsimp [A];linarith [hMid])
  obtain ⟨C,hC,hCA⟩:=steklov_perimeter_mesh_approx L hη (hη'.trans (by norm_num)) hA2
  have hCsmall : C.η≤1/8:=hC ▸ hη'
  refine ⟨C,hCsmall,A,hA0,?_,hCA⟩
  change Real.pi*(1+8*(2*C.η))<A*B
  rw [hC]
  have H := mul_lt_mul_of_pos_right hA1 hBp
  have HQ : q*B=Real.pi:=div_mul_cancel₀ _ hBp.ne'
  rw [mul_assoc,HQ] at H
  nlinarith only [H]

theorem steklov_nondegenerate_aligned_slope (K : ℕ→DiameterAlignedBody) (L : DiameterAlignedBody)
    (k : ℕ→ℕ) (hk : Tendsto k atTop atTop)
    (hD : Tendsto (fun n=>hausdorffDist (K n).carrier L.carrier) atTop (𝓝 0))
    {B : ℝ} (hB : Real.pi/steklovPerimeter L.carrier<B) :
    ∀ᶠ n in atTop,steklovActualEigenvalue (K n) (k n)/(k n:ℝ)<B := by
  obtain ⟨C,hC,A,hA,hSharp,hLen⟩:=steklov_perimeter_mesh_for_slope L hB
  obtain ⟨H,hH,hWide⟩:=steklov_convergent_width_lower K L hD
  let D:=C.widen hC
  let F:=1+8*D.η
  let d:=D.depth H
  have hd : 0<d:=D.depth_pos hH
  have hF : 0<F:=by dsimp [F];have:=D.ηpos;positivity
  have hBp : 0<B:=(div_pos Real.pi_pos (steklov_perimeter_pos L)).trans hB
  have hRate : 1<A*B/(Real.pi*F) := (lt_div_iff₀ (mul_pos Real.pi_pos hF)).2 (by simpa [F] using hSharp)
  let q:=A*B/(Real.pi*F)
  let Z:=A/(2*d*Real.pi)+2*(D.m:ℝ)
  have hq : 0<q-1:=sub_pos.mpr hRate
  obtain ⟨N,hN⟩:=exists_nat_gt (max (Z/(q-1)) (F/(2*d*B)))
  have hK := hk.eventually (eventually_ge_atTop (max N 1))
  filter_upwards [hK,hWide,C.length_eventual_lower hC K L hD hLen] with n hn hW hLenN
  have hnN : N≤k n:=(le_max_left _ _).trans hn
  have hn1 : 1≤k n:=(le_max_right _ _).trans hn
  have hkP : 0<(k n:ℝ):=Nat.cast_pos.mpr (zero_lt_one.trans_le hn1)
  by_contra! hNot
  have ht := (le_div_iff₀ hkP).mp hNot
  let t:=steklovActualEigenvalue (K n) (k n)
  have ht0 : 0<t:=(mul_pos hBp hkP).trans_le ht
  have hNum : (N:ℝ)≤k n:=by exact_mod_cast hnN
  have hZ : Z<(k n:ℝ)*(q-1):=
    ((div_lt_iff₀ hq).mp ((le_max_left _ _).trans_lt hN)).trans_le (mul_le_mul_of_nonneg_right hNum hq.le)
  have hT : 0≤t/F-1/(2*d) := by
    have H0 := ((div_lt_iff₀ (show 0<2*d*B by positivity)).mp ((le_max_right _ _).trans_lt hN)).trans_le
      (mul_le_mul_of_nonneg_right hNum (by positivity : 0≤2*d*B))
    have H1 : F<t*(2*d) := by nlinarith only [H0,mul_le_mul_of_nonneg_right ht (by positivity : 0≤2*d)]
    apply sub_nonneg.mpr
    apply (div_le_div_iff₀ (by positivity : 0<2*d) hF).2
    simpa only [one_mul] using H1.le
  obtain ⟨W,hFin,hDim,hAd,hNeg,hQ⟩:=D.both_span (K n) hH hW ht0 hT
  have hCap := (K n).actual_trial_index_cap_of_classical_complement (steklov_actual_lower_complement (K n) (k n))
  have hWDim : (Module.finrank ℝ W:ℝ)≤k n := by
    exact_mod_cast hCap W hFin (fun u hu=>⟨(hAd u hu).1,by obtain ⟨L,hL⟩:=(hAd u hu).2;exact ⟨L,hL.lipschitzOnWith⟩⟩) hNeg hQ
  have hL := mul_le_mul_of_nonneg_right hLenN.le (div_nonneg hT Real.pi_pos.le)
  have hGain : q*(k n:ℝ)-Z ≤ A*((t/F-1/(2*d))/Real.pi)-2*(D.m:ℝ) := by
    have H := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sub_le_sub_right (div_le_div_of_nonneg_right ht hF.le) (1/(2*d))) Real.pi_pos.le) hA.le
    have HE : q*(k n:ℝ)-Z=A*((B*(k n:ℝ)/F-1/(2*d))/Real.pi)-2*(D.m:ℝ) := by
      unfold q Z
      field_simp [Real.pi_ne_zero,hF.ne',hd.ne'] <;> ring
    rw [HE]
    exact sub_le_sub_right H _
  change (D.length (K n)+D.length (K n).actualMirroredBody)*((t/F-1/(2*d))/Real.pi)-2*(D.m:ℝ)≤_ at hDim
  change A*( (t/F-1/(2*d))/Real.pi)≤_ at hL
  nlinarith only [hZ,hGain,hDim,hL,hWDim]
#print axioms steklov_nondegenerate_aligned_slope
end SharpSteklov
