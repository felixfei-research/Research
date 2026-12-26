import KleinGordonSmallLeftDetour

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2100000

/-- The actual normalized truncated contour connectors at a fixed
positive distance beyond the resonance are exponentially small. -/
theorem actual_far_right_bank_connector (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (R : Wiener) (L r0 : ℝ) (hL : 0≤L) (hr0 : 0<r0) (hr01 : r0<1/2)
    (hR : ∀ p : ℂ,‖p-(firstOddResonance:ℂ)‖<r0→(firstOddResonance:ℂ)-p∈Complex.slitPlane→
      ‖diskExtendedBorel c C q hc3 hC hq hc p-(p-(firstOddResonance:ℂ))⁻¹ • R‖≤
        L*(1+|Real.log ‖p-(firstOddResonance:ℂ)‖|))
    (r x Y u v : ℝ) (hr : 0≤r) (hx : 0<x) (hY : 0<Y) (hxy : x+Y<r0)
    (hu : |u|≤Y) (hv : |v|≤Y) (huv : 0<u ∧ 0<v ∨ u<0 ∧ v<0) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let μ : ℂ := (firstOddResonance:ℂ)
    let P := truncatedBorelLaplace U (r:ℂ)
    let a : ℂ := μ+(x:ℂ)
    ‖Complex.exp ((r:ℂ)*μ) • (P (a+(v:ℂ)*Complex.I)-P (a+(u:ℂ)*Complex.I))‖≤
      Real.exp (-r*x)*(‖R‖/x+L*(1+|Real.log x|))*(2*Y) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let μ : ℂ := (firstOddResonance:ℂ)
  let P := truncatedBorelLaplace U (r:ℂ)
  let Pn : ℂ→Wiener := fun w=>Complex.exp ((r:ℂ)*μ) • P w
  let a : ℂ := μ+(x:ℂ)
  let p : ℝ→ℂ := fun s=>a+(s:ℂ)*Complex.I
  let F : ℂ→Wiener := fun w=>Complex.exp (-(r:ℂ)*(w-μ)) • U w
  let K := Real.exp (-r*x)*(‖R‖/x+L*(1+|Real.log x|))
  have hK : 0≤K := by unfold K;positivity
  have hgeo (s : ℝ) (hs : s∈uIcc u v) :
      p s∈FirstOpenDomain ∧ μ-p s∈Complex.slitPlane ∧ ‖p s-μ‖<r0 ∧ x≤‖p s-μ‖ := by
    have hsy : s≠0 := by
      rw [mem_uIcc] at hs
      rcases huv with h|h
      · exact (hs.elim (fun hh=>h.1.trans_le hh.1) (fun hh=>h.2.trans_le hh.1)).ne'
      · exact (hs.elim (fun hh=>hh.2.trans_lt h.2) (fun hh=>hh.2.trans_lt h.1)).ne
    have hsY : |s|≤Y := by
      rw [mem_uIcc] at hs
      have h1 := abs_le.mp hu
      have h2 := abs_le.mp hv
      exact abs_le.mpr (hs.elim (fun hh=>⟨h1.1.trans hh.1,hh.2.trans h2.2⟩) (fun hh=>⟨h2.1.trans hh.1,hh.2.trans h1.2⟩))
    have hi : (p s).im=s := by simp [p,a,μ,Complex.add_im,Complex.mul_im]
    have he : p s-μ=(x:ℂ)+(s:ℂ)*Complex.I := by unfold p a;ring
    refine ⟨Or.inl (show (p s).im≠0 from by rw [hi];exact hsy),?_,?_,?_⟩
    · rw [Complex.mem_slitPlane_iff]
      right
      rw [Complex.sub_im,Complex.ofReal_im,zero_sub,hi,neg_ne_zero]
      exact hsy
    · rw [he]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,Real.norm_eq_abs]
      linarith
    · rw [he]
      have hh := Complex.abs_re_le_norm ((x:ℂ)+(s:ℂ)*Complex.I)
      simpa [Complex.add_re,Complex.mul_re,abs_of_pos hx] using hh
  have hd (s : ℝ) (hs : s∈uIcc u v) : HasDerivAt Pn (F (p s)) (p s) := by
    have h := actual_borel_laplace_primitive c C q hc3 hC hq hc (r:ℂ) (p s) (hgeo s hs).1
    have h0 : HasDerivAt P (Complex.exp (-(r:ℂ)*p s) • U (p s)) (p s) := h
    have h1 := h0.const_smul (Complex.exp ((r:ℂ)*μ))
    apply h1.congr_deriv
    unfold F
    rw [smul_smul,←Complex.exp_add,show (r:ℂ)*μ+(-(r:ℂ)*p s)= -(r:ℂ)*(p s-μ) by ring]
  have hc' : ContinuousOn (fun s:ℝ=>F (p s)) (uIcc u v) := by
    intro s hs
    have hU0 : ContinuousAt U (p s) :=
      (diskExtendedBorel_analyticAt_domain c C q hc3 hC hq hc _ (hgeo s hs).1).continuousAt
    have hF0 : ContinuousAt F (p s) :=
      (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))).smul hU0
    have hpC : Continuous p := by unfold p;fun_prop
    exact (ContinuousAt.comp (f:=p) (g:=F) (x:=s) hF0 hpC.continuousAt).continuousWithinAt
  have hPath := affine_path_primitive_integral Pn F a Complex.I u v hd hc'
  have hnorm (s : ℝ) (hs : s∈uIcc u v) : ‖Complex.I • F (p s)‖≤K := by
    obtain ⟨hp,hs0,hnear,hlo⟩ := hgeo s hs
    have hδ : 0<‖p s-μ‖ := hx.trans_le hlo
    have hδ1 : ‖p s-μ‖<1 := hnear.trans (by linarith)
    have hlog : |Real.log ‖p s-μ‖|≤|Real.log x| := by
      rw [abs_of_neg (Real.log_neg hδ hδ1),abs_of_neg (Real.log_neg hx (hlo.trans_lt hδ1))]
      linarith [Real.log_le_log hx hlo]
    have hU : ‖U (p s)‖≤‖R‖/x+L*(1+|Real.log x|) := by
      have hrem := hR _ hnear hs0
      change ‖U (p s)-(p s-μ)⁻¹ • R‖≤_ at hrem
      have hPole : ‖(p s-μ)⁻¹ • R‖≤‖R‖/x := by
        rw [norm_smul,norm_inv,div_eq_mul_inv,mul_comm ‖R‖]
        exact mul_le_mul_of_nonneg_right (inv_le_inv₀ hδ hx |>.2 hlo) (norm_nonneg _)
      have hRemainder := hrem.trans (mul_le_mul_of_nonneg_left (add_le_add_left hlog _) hL)
      have hh := (norm_sub_le_norm_sub_add_norm_sub (U (p s)) ((p s-μ)⁻¹ • R) 0)
      simp only [sub_zero] at hh
      linarith
    have he : (-(r:ℂ)*(p s-μ)).re= -r*x := by simp [p,a,μ,Complex.mul_re,Complex.add_re,Complex.sub_re,Complex.neg_re]
    unfold F K
    rw [norm_smul,Complex.norm_I,one_mul,norm_smul,Complex.norm_exp,he]
    exact mul_le_mul_of_nonneg_left hU (Real.exp_nonneg _)
  have hlen : |v-u|≤2*Y := by
    exact (abs_sub _ _).trans (by linarith)
  change ‖Complex.exp ((r:ℂ)*μ) • (P (p v)-P (p u))‖≤K*(2*Y)
  rw [smul_sub]
  change ‖Pn (p v)-Pn (p u)‖≤K*(2*Y)
  rw [←hPath]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs=>hnorm s (uIoc_subset_uIcc hs))).trans (mul_le_mul_of_nonneg_left hlen hK)

end KGActual
#print axioms KGActual.actual_far_right_bank_connector
