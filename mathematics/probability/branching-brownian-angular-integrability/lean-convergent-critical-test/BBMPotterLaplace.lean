import BBMWeightedEndpoint
import Mathlib.MeasureTheory.Function.JacobianOneDim
open Set MeasureTheory Filter
open scoped ENNReal
namespace BBMConvergent

noncomputable def mixtureWeight (L : ℝ→ℝ) (δ : ℝ) : ℝ :=
  1/(δ*L (1/δ))

noncomputable def laplaceKernel (L : ℝ→ℝ) (d z : ℝ) : ℝ≥0∞ :=
  ∫⁻ δ in Ioc 0 d, ENNReal.ofReal (Real.exp (-δ*z)*mixtureWeight L δ)

noncomputable def potterLaplace (L : ℝ→ℝ) (z v : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-v)/v*(L z/L (z/v)))

theorem laplace_actual_substitution (L : ℝ→ℝ) {d z : ℝ}
    (hL : Measurable L) (hz : 0<z) (hd : 0<d)
    (hpos : ∀ v∈Ioc 0 (d*z),0<L (z/v)) (hLz : 0≤L z) :
    ENNReal.ofReal (L z)*laplaceKernel L d z =
      ∫⁻ v in Ioc 0 (d*z), potterLaplace L z v := by
  let S := Ioc (0:ℝ) (d*z)
  let f (v : ℝ) := v/z
  have himg : f '' S=Ioc 0 d := by
    ext x; constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨div_pos hv.1 hz,(div_le_iff₀ hz).2 hv.2⟩
    · intro hx
      exact ⟨x*z,⟨mul_pos hx.1 hz,mul_le_mul_of_nonneg_right hx.2 hz.le⟩,mul_div_cancel_right₀ _ hz.ne'⟩
  have hInject : InjOn f S := by
    intro x hx y hy h
    exact (div_left_inj' hz.ne').1 h
  have hD (x : ℝ) (hx : x∈S) : HasDerivWithinAt f z⁻¹ S x := by
    simpa [f,one_div] using ((hasDerivAt_id x).div_const z).hasDerivWithinAt
  unfold laplaceKernel
  rw [← himg,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc hD hInject,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := S) measurableSet_Ioc] with v hv
  have hv0 : 0<v := hv.1
  have hZv : 0<L (z/v) := hpos v hv
  have harg : 1/f v=z/v := by dsimp [f]; field_simp
  have hE : -(f v)*z= -v := by dsimp [f]; field_simp
  unfold potterLaplace mixtureWeight
  rw [harg,hE,abs_of_nonneg (inv_nonneg.2 hz.le),
    ← ENNReal.ofReal_mul (inv_nonneg.2 hz.le),← ENNReal.ofReal_mul hLz]
  congr 1
  dsimp [f]
  field_simp

structure PotterControl (L : ℝ→ℝ) (X b P : ℝ) : Prop where
  threshold : 0<X
  exponent : 0<b
  constant : 1≤P
  meas : Measurable L
  positive : ∀ x≥X,0<L x
  ratio : ∀ x≥X,∀ y≥X,
    L x / L y ≤ P*max ((x/y)^(b/2)) ((x/y)^(3*b/2))

noncomputable def potterEnvelope (b : ℝ) : ℝ≥0∞ :=
  ∫⁻ v in Ioi 0, ENNReal.ofReal (Real.exp (-v)*v^(b/2-1)+Real.exp (-v)*v^(3*b/2-1))

theorem potterEnvelope_finite {b : ℝ} (hb : 0<b) : potterEnvelope b≠⊤ := by
  have hi (a : ℝ) (ha : -1<a) :
    IntegrableOn (fun v : ℝ => Real.exp (-v)*v^a) (Ioi 0) := by
    simpa [mul_comm] using integrableOn_rpow_mul_exp_neg_rpow (s := a) (p := 1) ha le_rfl
  have h1 := hi (b/2-1) (by linarith)
  have h3 := hi (3*b/2-1) (by linarith)
  unfold potterEnvelope
  have h : IntegrableOn (fun v : ℝ => Real.exp (-v)*v^(b/2-1)+Real.exp (-v)*v^(3*b/2-1)) (Ioi 0) := h1.add h3
  have hn : ∀ᵐ v ∂(volume.restrict (Ioi (0:ℝ))), 0≤Real.exp (-v)*v^(b/2-1)+Real.exp (-v)*v^(3*b/2-1) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hv.le _))
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hv.le _))
  rw [← ofReal_integral_eq_lintegral_ofReal h hn]
  exact ENNReal.ofReal_ne_top

theorem potter_laplace_two_sided {L : ℝ→ℝ} {X b P d z : ℝ}
    (H : PotterControl L X b P) (hd : 0<d) (hdX : d*X≤1)
    (hzX : X≤z) (hz2 : 2≤d*z) :
    ENNReal.ofReal (Real.exp (-2)/(2*P)) ≤ ENNReal.ofReal (L z)*laplaceKernel L d z ∧
      ENNReal.ofReal (L z)*laplaceKernel L d z ≤ ENNReal.ofReal P*potterEnvelope b := by
  have hz : 0<z := H.threshold.trans_le hzX
  have hP : 0<P := zero_lt_one.trans_le H.constant
  have hy (v) (hv : v∈Ioc 0 (d*z)) : X≤z/v := by
    apply (le_div_iff₀ hv.1).2
    have hh := mul_le_mul_of_nonneg_left hv.2 H.threshold.le
    nlinarith only [hh,mul_le_mul_of_nonneg_right hdX hz.le]
  rw [laplace_actual_substitution L H.meas hz hd (fun v hv => H.positive _ (hy v hv))
    (H.positive _ hzX).le]
  constructor
  · have hsub : Icc (1:ℝ) 2 ⊆ Ioc 0 (d*z) := by rintro v ⟨ha,hb⟩; exact ⟨by linarith,hb.trans hz2⟩
    have hl (v : ℝ) (hv : v∈Icc 1 2) : Real.exp (-2)/(2*P) ≤
        Real.exp (-v)/v*(L z/L (z/v)) := by
      have hv0 : 0<v := (hsub hv).1
      have hZ : 0<L z := H.positive _ hzX
      have hZv : 0<L (z/v) := H.positive _ (hy _ (hsub hv))
      have hX := H.ratio _ (hy v (hsub hv)) z hzX
      have hL : L (z/v)/L z ≤ P := by
        have he : z/v/z = v⁻¹ := by field_simp
        rw [he] at hX
        have h1 : v⁻¹≤1 := inv_le_one₀ hv0 |>.2 hv.1
        have h2 (q : ℝ) (hq : 0≤q) : v⁻¹^q≤1 := by
          simpa using Real.rpow_le_rpow (inv_nonneg.2 hv0.le) h1 hq
        refine hX.trans ?_
        simpa using mul_le_mul_of_nonneg_left (max_le (h2 _ (by linarith [H.exponent]))
          (h2 _ (by linarith [H.exponent]))) hP.le
      have hInv : 1/P ≤ L z/L (z/v) := by
        rw [div_le_div_iff₀ hP hZv]
        simpa [mul_comm] using (div_le_iff₀ hZ).1 hL
      have hE : Real.exp (-2)/2≤Real.exp (-v)/v :=
        (div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith [hv.2])) (by norm_num : (0:ℝ)≤2)).trans
          (div_le_div_of_nonneg_left (Real.exp_pos _).le hv0 hv.2)
      have h := mul_le_mul hE hInv (by positivity) (by positivity)
      convert h using 1
      ring
    calc
      _ = ∫⁻ _ in Icc (1:ℝ) 2, ENNReal.ofReal (Real.exp (-2)/(2*P)) := by
        norm_num [lintegral_const,Real.volume_Icc]
      _ ≤ ∫⁻ v in Icc (1:ℝ) 2,potterLaplace L z v := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
        exact ENNReal.ofReal_le_ofReal (hl _ hv)
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
  · rw [potterEnvelope,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono (show Ioc (0:ℝ) (d*z) ⊆ Ioi 0 from Ioc_subset_Ioi_self) le_rfl) le_rfl)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 (d*z)) measurableSet_Ioc] with v hv
    have hv0 : 0<v := hv.1
    have he : z/(z/v)=v := by field_simp
    have h := H.ratio z hzX (z/v) (hy v hv)
    rw [he] at h
    unfold potterLaplace
    rw [← ENNReal.ofReal_mul hP.le]
    apply ENNReal.ofReal_le_ofReal
    have hmax : max (v^(b/2)) (v^(3*b/2))≤ v^(b/2)+v^(3*b/2) :=
      max_le (le_add_of_nonneg_right (Real.rpow_nonneg hv0.le _))
        (le_add_of_nonneg_left (Real.rpow_nonneg hv0.le _))
    have h1 := mul_le_mul_of_nonneg_left ((h.trans (mul_le_mul_of_nonneg_left hmax hP.le)))
      (show 0≤Real.exp (-v)/v by positivity)
    rw [Real.rpow_sub hv0, Real.rpow_sub hv0,Real.rpow_one]
    convert h1 using 1
    ring
end BBMConvergent
