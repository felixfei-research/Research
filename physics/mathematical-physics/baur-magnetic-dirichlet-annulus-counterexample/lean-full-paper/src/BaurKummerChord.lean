import BaurKummerRadiusComparison
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace BaurAnnulus
set_option maxHeartbeats 1200000

theorem baur_kummer_chord_bound (m : ℕ) {ν b x : ℝ} (hν0 : 0≤ν) (hν1 : ν≤1)
    (hb : 0<b) (hzero : baurKummer m ν b=0) (hx : x∈Icc 0 b) :
    1-x/b≤baurKummer m ν x := by
  let c := baurKummerCoeff m ν
  have hc : BaurFactorialBound c := fun k=>baur_kummer_coeff_abs_bound m k hν0 hν1
  have Sx := baur_series_summable hc x
  have Sb := baur_series_summable hc b
  let q := x/b
  have hq : 0≤q := div_nonneg hx.1 hb.le
  have hq1 : q≤1 := (div_le_one hb).mpr hx.2
  have hterm (k : ℕ) : q*(c (k+1)*b^(k+1))≤c (k+1)*x^(k+1) := by
    have H : q^(k+1)≤q := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hq (pow_le_one₀ hq hq1)
    have hcb : c (k+1)*b^(k+1)≤0 :=
      mul_nonpos_of_nonpos_of_nonneg (baur_kummer_coeff_nonpos m k hν0 hν1) (by positivity)
    have hxq : x=q*b := by dsimp [q];field_simp
    calc
      _≤q^(k+1)*(c (k+1)*b^(k+1)) := mul_le_mul_of_nonpos_right H hcb
      _=_ := by rw [hxq,mul_pow];ring
  have H := Summable.tsum_le_tsum hterm ((summable_nat_add_iff 1).mpr Sb |>.mul_left q)
    ((summable_nat_add_iff 1).mpr Sx)
  have E0 : c 0=1 := by simp [c,baurKummerCoeff]
  have Eb : (∑' k:ℕ,c (k+1)*b^(k+1))= -1 := by
    change baurSeries c b=0 at hzero
    unfold baurSeries at hzero
    rw [Sb.tsum_eq_zero_add,E0] at hzero
    simpa using (show 1+(∑' k:ℕ,c (k+1)*b^(k+1))=0 from by simpa using hzero) |> eq_neg_of_add_eq_zero_right
  rw [tsum_mul_left,Eb] at H
  change 1-q≤baurSeries c x
  unfold baurSeries
  rw [Sx.tsum_eq_zero_add,E0]
  simp only [pow_zero,mul_one]
  linarith

theorem baur_kummer_radius_linear_gain (m : ℕ) {β b ν μ : ℝ}
    (hβ : 0<β) (hbb : β<b) (hb1 : b≤β+1)
    (E : ActualPositiveRadialEigen m β ν) (F : ActualPositiveRadialEigen m b μ)
    (hμ : μ≤1) (hF : F.v=baurKummer m μ) :
    ∃ D : ℝ, 0<D ∧ D = -(p m β*E.dv β)/((β+1)*(∫ x in (0:ℝ)..β,w m x)) ∧
      μ≤ν-D*(b-β) := by
  have hP : 0<p m β := by unfold p;positivity
  have hd := actual_positive_radial_deriv_neg m β ν E β hβ le_rfl
  have hp : 0< -(p m β*E.dv β) := neg_pos.mpr (mul_neg_of_pos_of_neg hP hd)
  have hI := baur_radius_overlap_positive m hβ hbb.le E F
  have hW : 0<(∫ x in (0:ℝ)..β,w m x) := by
    apply intervalIntegral.integral_pos hβ (w_continuous m).continuousOn
    · intro x hx; exact actual_radial_weight_nonneg m x hx.1.le
    · exact ⟨β/2,⟨by linarith,by linarith⟩,actual_radial_weight_pos m _ (by linarith)⟩
  let W := ∫ x in (0:ℝ)..β,w m x
  let C := -(p m β*E.dv β)
  let D := C/((β+1)*W)
  have hD : 0<D := by dsimp [D,C,W];positivity
  refine ⟨D,hD,rfl,?_⟩
  have hO : (∫ x in (0:ℝ)..β,w m x*E.v x*F.v x)≤W := by
    apply intervalIntegral.integral_mono_on hβ.le
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hβ.le]
      exact (((w_continuous m).continuousOn.mul E.cont_v).mul
        (F.cont_v.mono (fun x hx=>⟨hx.1,hx.2.trans hbb.le⟩)))
    · exact (w_continuous m).intervalIntegrable _ _
    · intro x hx
      have he := baur_positive_radial_le_one m hβ E x hx
      have hf := baur_positive_radial_le_one m (hβ.trans hbb) F x ⟨hx.1,hx.2.trans hbb.le⟩
      have hE := actual_positive_radial_nonneg m β ν E x hx
      have hF0 := actual_positive_radial_nonneg m b μ F x ⟨hx.1,hx.2.trans hbb.le⟩
      have hw := actual_radial_weight_nonneg m x hx.1
      calc
        _≤w m x*1*1 := mul_le_mul (mul_le_mul_of_nonneg_left he hw) hf hF0 (mul_nonneg hw (by norm_num))
        _=_ := by ring
  have hch : 1-β/b≤F.v β := by
    rw [hF]
    exact baur_kummer_chord_bound m F.nu_pos.le hμ (hβ.trans hbb)
      (by rw [←hF];exact F.outer) ⟨hβ.le,hbb.le⟩
  have hch' : (b-β)/(β+1)≤F.v β := by
    calc
      _≤(b-β)/b := div_le_div_of_nonneg_left (sub_nonneg.mpr hbb.le) (hβ.trans hbb) hb1
      _=1-β/b := by field_simp [(hβ.trans hbb).ne']
      _≤_ := hch
  have H := baur_radius_flux_identity m hβ hbb.le E F
  have hOrd := baur_positive_radius_order m hβ hbb E F
  have T : C*((b-β)/(β+1))≤(ν-μ)*W := by
    calc
      _≤C*F.v β := mul_le_mul_of_nonneg_left hch' hp.le
      _=(ν-μ)*(∫ x in (0:ℝ)..β,w m x*E.v x*F.v x) := by rw [H];dsimp [C];ring
      _≤_ := mul_le_mul_of_nonneg_left hO (sub_nonneg.mpr hOrd.le)
  have hden : 0< (β+1)*W := mul_pos (by linarith) hW
  have hfinal : D*(b-β)≤ν-μ := by
    dsimp [D]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    have H' := mul_le_mul_of_nonneg_right T (show 0≤β+1 by linarith)
    have he : C * ((b-β)/(β+1))*(β+1)=C*(b-β) := by field_simp
    rw [he] at H'
    linarith only [H',show (ν-μ)*W*(β+1)=(ν-μ)*((β+1)*W) by ring]
  linarith

#print axioms baur_kummer_chord_bound
#print axioms baur_kummer_radius_linear_gain
end BaurAnnulus
