import RadialCurvature
import SecondJetMin
namespace TruncatedCircumradius
open Set Filter
open scoped Topology
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem real_cos_mul_le_sin_on_quadrant {z : ℝ} (hz : 0 ≤ z) (hπ : z ≤ Real.pi/2) :
    z*Real.cos z ≤ Real.sin z := by
  let F := fun s : ℝ => Real.sin s - s*Real.cos s
  have hd (s : ℝ) : HasDerivAt F (s*Real.sin s) s := by
    convert (Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).mul (Real.hasDerivAt_cos s)) using 1
    simp
    <;> ring
  have hc : Continuous F := by unfold F; fun_prop
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi/2)) hc.continuousOn
    (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
    (by
      intro s hs
      rw [(hd s).deriv]
      have h := interior_subset (s := Icc 0 (Real.pi/2)) hs
      exact mul_nonneg h.1 (Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2,Real.pi_pos])))
  have hh := hmono (show (0:ℝ) ∈ Icc 0 (Real.pi/2) from ⟨le_rfl,by positivity⟩) ⟨hz,hπ⟩ hz
  simpa [F,sub_nonneg] using hh

theorem cosine_ray_center_eq {e : V} (he : ‖e‖=1) (k t : ℝ) :
    (fun s : ℝ => Real.cos (k*‖(s-t) • e‖)) =
      fun s => Real.cos (k*(s-t)) := by
  funext s
  rw [norm_smul,he,mul_one,Real.norm_eq_abs]
  by_cases h : 0 ≤ s-t
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h),mul_neg,Real.cos_neg]

theorem cosine_ray_contDiffAt {v e : V} (he : ‖e‖=1) (k t : ℝ) :
    ContDiffAt ℝ 2 (fun s : ℝ => Real.cos (k*‖v+(s-t) • e‖)) t := by
  by_cases hv : v = 0
  · subst v
    simp only [zero_add]
    rw [cosine_ray_center_eq he]
    exact (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt
  · have ha : ContDiff ℝ 2 (fun s : ℝ => v+(s-t) • e) :=
      contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
    have hn : ContDiffAt ℝ 2 (fun s : ℝ => ‖v+(s-t) • e‖) t :=
      ha.contDiffAt.norm ℝ (by simpa using hv)
    exact Real.contDiff_cos.contDiffAt.comp t (contDiffAt_const.mul hn)

theorem cosine_ray_curvature {v e : V} (he : ‖e‖=1) {k : ℝ} (hk : 0 ≤ k) (t : ℝ)
    (hπ : k*‖v‖ ≤ Real.pi/2) :
    deriv (deriv (fun s : ℝ => Real.cos (k*‖v+(s-t) • e‖))) t ≤
      -k^2*Real.cos (k*‖v‖) := by
  by_cases hv : v = 0
  · subst v
    simp only [zero_add,norm_zero,mul_zero,Real.cos_zero,mul_one]
    rw [cosine_ray_center_eq he]
    have d1 : deriv (fun s : ℝ => Real.cos (k*(s-t))) =
        fun s => -(Real.sin (k*(s-t)))*k := by
      funext s
      simpa using (((hasDerivAt_id s).sub_const t).const_mul k).cos.deriv
    rw [d1]
    have d2 := ((((hasDerivAt_id t).sub_const t).const_mul k).sin.neg).mul_const k
    have H := d2.deriv
    simp only [id_eq,Pi.neg_apply,sub_self,mul_zero,Real.cos_zero,one_mul,mul_one] at H
    rw [H]
    nlinarith
  · rw [cosine_ray_curvature_off_center he hv]
    let r := ‖v‖
    let p := axis e v
    have hr : 0 < r := norm_pos_iff.mpr hv
    have hp : |p| ≤ r := by
      have h := abs_real_inner_le_norm e v
      simpa [p,axis,r,he] using h
    have hcoef : 0 ≤ 1 - (p/r)^2 := by
      have hh : -1 ≤ p/r ∧ p/r ≤ 1 := ⟨(le_div_iff₀ hr).2 (by
        rw [neg_one_mul]; exact (abs_le.mp hp).1), (div_le_one hr).2 (abs_le.mp hp).2⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (by linarith [hh.1] : 0 ≤ 1+p/r)]
    have hs := real_cos_mul_le_sin_on_quadrant (mul_nonneg hk hr.le) hπ
    have hineq : k^2*Real.cos (k*r) ≤ k*Real.sin (k*r)/r := by
      apply (le_div_iff₀ hr).2
      nlinarith [mul_le_mul_of_nonneg_left hs hk]
    have hid : 1/r-p^2/r^3 = (1-(p/r)^2)/r := by field_simp [hr.ne']
    change -(k^2)*Real.cos (k*r)*(p/r)^2 - k*Real.sin (k*r)*(1/r-p^2/r^3) ≤
      -k^2*Real.cos (k*r)
    rw [hid]
    have h := mul_le_mul_of_nonneg_right hineq hcoef
    nlinarith only [h,show k*Real.sin (k*r)*((1-(p/r)^2)/r) =
      (k*Real.sin (k*r)/r)*(1-(p/r)^2) by ring]

theorem radial_cos_viscosity (c : V) {k : ℝ} (hk : 0 ≤ k) (Ω : Set V)
    (hr : ∀ x ∈ Ω, k*‖x-c‖ ≤ Real.pi/2) :
    LargestHessianSupersolution Ω (k^2) (fun x => Real.cos (k*‖x-c‖)) := by
  intro x hx G hG hev hg e he t
  let f := fun s : ℝ => Real.cos (k*‖(x-c)+(s-t) • e‖)
  let g := fun s : ℝ => G (x+(s-t) • e)
  have hfx : ContDiffAt ℝ 2 f t := cosine_ray_contDiffAt he k t
  have hline : ContDiff ℝ 2 (fun s : ℝ => x+(s-t) • e) :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  have hgx : ContDiffAt ℝ 2 g t := by
    have h0 : x+(t-t) • e=x := by simp
    have hg' : ContDiffAt ℝ 2 G (x+(t-t) • e) := by rwa [h0]
    exact hg'.comp t hline.contDiffAt
  have hsub := hfx.sub hgx
  have htest : ∀ᶠ s in 𝓝 t, (f-g) t ≤ (f-g) s := by
    have h0 : x+(t-t) • e=x := by simp
    have hT : Tendsto (fun s : ℝ => x+(s-t) • e) (𝓝 t) (𝓝 x) :=
      by
        have HT : Tendsto (fun s : ℝ => x+(s-t) • e) (𝓝 t) (𝓝 (x+(t-t) • e)) := hline.continuous.continuousAt
        rwa [h0] at HT
    filter_upwards [hT.eventually hev] with s hs
    have hshift : x+(s-t) • e-c = (x-c)+(s-t) • e := by abel
    change G (x+(s-t) • e) ≤ Real.cos (k*‖x+(s-t) • e-c‖) at hs
    rw [hshift] at hs
    show f t-g t ≤ f s-g s
    have hz : f t-g t=0 := by simp [f,g,hG]
    rw [hz]
    exact sub_nonneg.mpr hs
  have evf := hfx.eventually (by norm_num)
  have evg := hgx.eventually (by norm_num)
  have hevD : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (f-g) s := by
    filter_upwards [evf,evg] with s hf hg
    exact (hf.sub hg).differentiableAt (by decide)
  have fd : ContDiffAt ℝ 1 (deriv f) t :=
    ((ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).contDiff.contDiffAt.comp t
      (hfx.fderiv_right (m:=1) (by decide)))
  have gd : ContDiffAt ℝ 1 (deriv g) t :=
    ((ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).contDiff.contDiffAt.comp t
      (hgx.fderiv_right (m:=1) (by decide)))
  have hD : deriv (f-g) =ᶠ[𝓝 t] deriv f - deriv g := by
    filter_upwards [evf,evg] with s hf hg
    exact deriv_sub (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide))
  have hd2 := (fd.differentiableAt (by decide)).hasDerivAt.sub (gd.differentiableAt (by decide)).hasDerivAt
  have hd3 := hd2.congr_of_eventuallyEq hD
  have hn := local_min_second_jet_nonneg htest hevD hd3.differentiableAt
  rw [hd3.deriv] at hn
  have hbound := cosine_ray_curvature he hk t (hr x hx)
  change deriv (deriv g) t+k^2*Real.cos (k*‖x-c‖) ≤ 0
  change deriv (deriv f) t ≤ _ at hbound
  linarith
end
end TruncatedCircumradius
