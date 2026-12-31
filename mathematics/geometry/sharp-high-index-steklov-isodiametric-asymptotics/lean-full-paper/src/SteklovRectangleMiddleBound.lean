import SteklovRectangleTransverse
import SteklovRectangleSeries
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 3000000

theorem steklov_transverse_low_mode_penalty {h : ℝ} (hh : 0<h) {t : ℝ} (ht : 0≤t) (htH : t≤h⁻¹)
    (q : ℝ) (f g : ℝ→ℝ) (hf : Continuous f) (hg : Continuous g) (hD : ∀ y,HasDerivAt f (g y) y) :
    t*(f 0^2+f (2*h)^2)≤ (∫ y in (0:ℝ)..2*h,g y^2+q^2*f y^2)+t/2*(f 0+f (2*h))^2 := by
  have H:=steklov_interval_FTC_gap (show (0:ℝ)<2*h by positivity) f g hf hg hD
  have H1 : 0≤∫ y in (0:ℝ)..2*h,q^2*f y^2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _=>by positivity)
  have H2 : (f (2*h)-f 0)^2/(2*h)≤∫ y in (0:ℝ)..2*h,g y^2 :=
    (div_le_iff₀ (by positivity)).2 (by simpa only [sub_zero,mul_comm] using H)
  have H3 : t/2*(f (2*h)-f 0)^2≤(f (2*h)-f 0)^2/(2*h) := by
    have Ht : t/2≤(2*h)⁻¹ := by
      rw [mul_inv_rev]
      linarith
    rw [show (f (2*h)-f 0)^2/(2*h)=(2*h)⁻¹*(f (2*h)-f 0)^2 by ring]
    exact mul_le_mul_of_nonneg_right Ht (sq_nonneg _)
  rw [intervalIntegral.integral_add ((hg.pow 2).intervalIntegrable _ _) ((continuous_const.mul (hf.pow 2)).intervalIntegrable _ _)]
  nlinarith only [H2,H3,H1]

theorem steklov_rect_middle_count {a h s : ℝ} (ha : 0<a) (hh : 0<h) (hs : 0<s) (hs1 : s≤1)
    (M : ℕ) (hBudget : a*stripRootEven s/(Real.pi*h)≤M)
    (f : ℝ×ℝ→ℝ) (hf : ContDiff ℝ 1 f) :
    (s/h)*steklovRectLongTrace a (2*h) f≤steklovRectEnergy a (2*h) f+
      (s/h)/2*∑ n∈Finset.range M,(steklovRectCoeff a f n 0+steklovRectCoeff a f n (2*h))^2 := by
  let t:=s/h
  let B (n : ℕ):=steklovRectCoeff a f n 0 ^2+steklovRectCoeff a f n (2*h)^2
  let E:=steklovRectCoeffEnergy a (2*h) f
  let R (n : ℕ):=if n<M then t/2*(steklovRectCoeff a f n 0+steklovRectCoeff a f n (2*h))^2 else 0
  obtain ⟨hB,HB⟩:=steklov_rect_longTrace_series ha (2*h) hf.continuous
  obtain ⟨hE,HE⟩:=steklov_rect_energy_series ha (2*h) hf
  have ht : 0≤t:=by unfold t;positivity
  have hth : t≤h⁻¹ := by rw [←one_div]; exact div_le_div_of_nonneg_right hs1 hh.le
  have hR : Summable R := by
    apply summable_of_ne_finset_zero (s:=Finset.range M)
    intro n hn
    exact if_neg (fun hn'=>hn (Finset.mem_range.mpr hn'))
  have HR : ∑' n,R n=t/2*∑ n∈Finset.range M,(steklovRectCoeff a f n 0+steklovRectCoeff a f n (2*h))^2 := by
    rw [tsum_eq_sum (s:=Finset.range M) (fun n hn=>if_neg (fun hn'=>hn (Finset.mem_range.mpr hn'))),Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n hn=>if_pos (Finset.mem_range.mp hn))
  have H (n : ℕ) : t*B n≤E n+R n := by
    let c:=steklovRectCoeff a f n
    let d:=steklovRectCoeffD a f n
    let q:=endoModeFreq a false n
    have hc:=steklov_axis_parametric_cont a f hf.continuous n
    have hd:Continuous d:=steklov_axis_parametric_cont a (fun z=>fderiv ℝ f z (0,1)) (endo_rect_actual_partial_cont hf _) n
    have hDer (y : ℝ) : HasDerivAt c (d y) y := steklov_axis_parametric_derivative a f hf n y
    have HE' : E n=∫ y in (0:ℝ)..2*h,d y^2+q^2*c y^2 := by
      unfold E steklovRectCoeffEnergy
      rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*h)]
      congr 1;funext y;dsimp [c,d,q];ring
    rw [HE']
    by_cases hn:n<M
    · rw [show R n=t/2*(c 0+c (2*h))^2 from if_pos hn]
      exact steklov_transverse_low_mode_penalty hh ht hth q c d hc hd hDer
    · have hnR : (M:ℝ)≤n := by exact_mod_cast Nat.le_of_not_gt hn
      have hq : q = (Real.pi/a)*(n:ℝ) := by unfold q endoModeFreq endoTrigIndex endoFrequency; simp;ring
      obtain ⟨hRoot,hRootEq⟩:=stripRootEven_spec hs
      have Hq : stripRootEven s≤q*h := by
        have H:= (div_le_iff₀ (mul_pos Real.pi_pos hh)).mp (hBudget.trans hnR)
        rw [hq,div_mul_eq_mul_div,mul_div_assoc]
        have H0 : a*stripRootEven s≤(n:ℝ)*(Real.pi*h):=H
        have H1 : stripRootEven s≤((n:ℝ)*(Real.pi*h))/a := (le_div_iff₀ ha).2 (by linarith only [H0])
        convert H1 using 1 <;> field_simp [ha.ne'] <;> ring
      have hQ0 : 0<q*h:=hRoot.trans_le Hq
      have hDisp := evenDisp_strictMonoOn.monotoneOn hRoot hQ0 Hq
      rw [hRootEq] at hDisp
      have hTb : t≤q*evenRatio (q*h) := by
        unfold t evenDisp at *
        apply (div_le_iff₀ hh).2
        nlinarith only [hDisp]
      rw [show R n=0 from if_neg hn,add_zero]
      exact (mul_le_mul_of_nonneg_right hTb (by unfold B;positivity)).trans
        (steklov_transverse_ground_bound hh q c d hc hd hDer)
  have Hsum := (hB.mul_left t).tsum_le_tsum H (hE.add hR)
  rw [tsum_mul_left,hE.tsum_add hR,HB,HE,HR] at Hsum
  exact Hsum
#print axioms steklov_transverse_low_mode_penalty
#print axioms steklov_rect_middle_count
end SharpSteklov
