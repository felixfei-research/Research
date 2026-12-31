import BaurAnnularLipschitzCutoff
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace BaurAnnulus
set_option maxHeartbeats 1800000

theorem baur_annular_cutoff_eventually_deriv_zero {l u:ℝ} {z:ℂ} (hz:z∈actualAnnulus l u):
    ∀ᶠ n:ℕ in atTop,fderiv ℝ (baurAnnularCutoff l u (baurPunctureTime n)) z=0 := by
  have hL:0<‖z‖-l:=sub_pos.mpr hz.1
  have hR:0<u-‖z‖:=sub_pos.mpr hz.2
  filter_upwards [baur_puncture_time_tendsto.eventually_ge_atTop (max (3/(‖z‖-l)) (3/(u-‖z‖)))] with n hn
  have ht:=baur_puncture_time_pos n
  have h1:(2:ℝ)/baurPunctureTime n<‖z‖-l := (div_lt_iff₀ ht).mpr
    (by have H:3/(‖z‖-l)≤baurPunctureTime n:=(le_max_left _ _).trans hn
        have T:3≤baurPunctureTime n*(‖z‖-l):=(div_le_iff₀ hL).mp H
        nlinarith)
  have h2:(2:ℝ)/baurPunctureTime n<u-‖z‖ := (div_lt_iff₀ ht).mpr
    (by have H:3/(u-‖z‖)≤baurPunctureTime n:=(le_max_right _ _).trans hn
        have T:3≤baurPunctureTime n*(u-‖z‖):=(div_le_iff₀ hR).mp H
        nlinarith)
  exact baur_annular_cutoff_interior_deriv_zero ht (by linarith) (by linarith)

theorem baur_annular_radial_distance (z:ℂ) (hz:0<‖z‖) (r:ℝ) (hr:0≤r):
    ‖(r/‖z‖:ℝ) • z‖=r ∧ ‖z-(r/‖z‖:ℝ) • z‖=|‖z‖-r| := by
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr hz.le)]
    field_simp
  · calc
      ‖z-(r/‖z‖:ℝ) • z‖ = ‖((1:ℝ)-r/‖z‖) • z‖ := by rw [sub_smul,one_smul]
      _ = |‖z‖-r| := by
        rw [norm_smul,Real.norm_eq_abs]
        rw [show (1:ℝ)-r/‖z‖=(‖z‖-r)/‖z‖ by field_simp,abs_div,abs_of_pos hz]
        field_simp

theorem baur_annular_lipschitz_boundary_bound {l u:ℝ} (hl:0<l) {f:ℂ→ℂ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hs:∀ z,z∉actualAnnulus l u→f z=0) {z:ℂ}
    (hz:z∈actualAnnulus l u):
    ‖f z‖≤(K:ℝ)*(‖z‖-l) ∧ ‖f z‖≤(K:ℝ)*(u-‖z‖) := by
  have hz0:0<‖z‖:=hl.trans hz.1
  have hleft:=baur_annular_radial_distance z hz0 l hl.le
  have hright:=baur_annular_radial_distance z hz0 u (hz0.trans hz.2).le
  have hfl:f ((l/‖z‖:ℝ) • z)=0:=hs _ (by intro H;have J:=H.1;rw [hleft.1] at J;exact lt_irrefl _ J)
  have hfr:f ((u/‖z‖:ℝ) • z)=0:=hs _ (by intro H;have J:=H.2;rw [hright.1] at J;exact lt_irrefl _ J)
  have H1:=hf.dist_le_mul z ((l/‖z‖:ℝ) • z)
  have H2:=hf.dist_le_mul z ((u/‖z‖:ℝ) • z)
  rw [dist_eq_norm,dist_eq_norm,hfl,sub_zero,hleft.2,abs_of_nonneg (sub_nonneg.mpr hz.1.le)] at H1
  rw [dist_eq_norm,dist_eq_norm,hfr,sub_zero,hright.2,abs_of_nonpos (sub_nonpos.mpr hz.2.le)] at H2
  exact ⟨H1,by linarith⟩

def baurAnnularCutoffError (l u:ℝ) (n:ℕ) (f:ℂ→ℂ) (v:ℂ) (z:ℂ):ℂ:=
  (-Complex.I*(fderiv ℝ (baurAnnularCutoff l u (baurPunctureTime n)) z v:ℂ))*f z

theorem baur_annular_cutoff_error_bound {l u:ℝ} (hl:0<l) {f:ℂ→ℂ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hs:∀ z,z∉actualAnnulus l u→f z=0)
    {M:ℝ} (hM:0≤M) (hMb:∀ x,|deriv Real.smoothTransition x|≤M) (n:ℕ) (v z:ℂ):
    ‖baurAnnularCutoffError l u n f v z‖≤4*M*(K:ℝ)*‖v‖ := by
  let t:=baurPunctureTime n
  have ht:=baur_puncture_time_pos n
  by_cases hz:z∈actualAnnulus l u
  · have hD:=baur_annular_cutoff_deriv_bound (u:=u) hl ht hM hMb z v
    have hF:=baur_annular_lipschitz_boundary_bound hl hf hs hz
    unfold baurAnnularCutoffError
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    by_cases hL:l+2/t<‖z‖
    · by_cases hR:‖z‖<u-2/t
      · rw [baur_annular_cutoff_interior_deriv_zero ht hL hR,ContinuousLinearMap.zero_apply,abs_zero,zero_mul];positivity
      · have hF':‖f z‖≤(K:ℝ)*(2/t):=hF.2.trans (mul_le_mul_of_nonneg_left (by linarith [not_lt.mp hR]) K.coe_nonneg)
        calc
          _≤(2*M*t*‖v‖)*((K:ℝ)*(2/t)):=mul_le_mul hD hF' (norm_nonneg _) (by positivity)
          _=4*M*(K:ℝ)*‖v‖:=by field_simp [show t≠0 from ht.ne'] <;> ring
    · have hF':‖f z‖≤(K:ℝ)*(2/t):=hF.1.trans (mul_le_mul_of_nonneg_left (by linarith [not_lt.mp hL]) K.coe_nonneg)
      calc
        _≤(2*M*t*‖v‖)*((K:ℝ)*(2/t)):=mul_le_mul hD hF' (norm_nonneg _) (by positivity)
        _=4*M*(K:ℝ)*‖v‖:=by field_simp [show t≠0 from ht.ne'] <;> ring
  · simp only [baurAnnularCutoffError,hs z hz,mul_zero,norm_zero];positivity

#print axioms baur_annular_cutoff_eventually_deriv_zero
#print axioms baur_annular_lipschitz_boundary_bound
#print axioms baur_annular_cutoff_error_bound
end BaurAnnulus
