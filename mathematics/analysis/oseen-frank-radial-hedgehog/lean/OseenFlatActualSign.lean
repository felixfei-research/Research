import OseenFlatActualMoments
open Real Set intervalIntegral MeasureTheory
noncomputable section
namespace OseenFlat

def Sf (a c : ℝ) : ℝ :=
  2*Real.cos (a*c)+(a*c/2)*Real.sin (a*c)+(5/4)*a^2*(2*c^2-1)
def Vf (a c : ℝ) : ℝ :=
  Real.sin (a*c)-(a*c/2)*Real.cos (a*c)-(5/4)*a^2*(a*c)*(1-c^2)
def Slast (c : ℝ) : ℝ := 2*Real.cos c+(9/8)*(2*c^2-1)
def Vlast (c : ℝ) : ℝ := Real.sin c-(9/8)*c*(1-c^2)
def Fmid (a : ℝ) : ℝ := avg (fun c => (Sf a c)^2+8*(Vf a c)^2-4)
def Flast : ℝ := avg (fun c => (Slast c)^2+8*(Vlast c)^2-4)

theorem square_error_upper (x y A E : ℝ) (hA : |x|≤A) (hE : |y-x|≤E) :
    y^2-x^2≤2*A*E+E^2 := by
  have hA0 := (abs_nonneg x).trans hA
  have hE0 := (abs_nonneg (y-x)).trans hE
  have hd : (y-x)^2≤E^2 := by
    rw [←sq_abs (y-x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hE 2
  have hprod : x*(y-x)≤A*E := by
    calc
      _ ≤ |x*(y-x)| := le_abs_self _
      _ = |x| * |y-x| := abs_mul _ _
      _ ≤ _ := mul_le_mul hA hE (abs_nonneg _) hA0
  nlinarith only [hd,hprod]

theorem avg_mono_cos {f g : ℝ→ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ c, |c|≤1 → f c≤g c) : avg f≤avg g := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply intervalIntegral.integral_mono_on (by positivity)
    ((hf.comp Real.continuous_cos).intervalIntegrable (μ:=volume) 0 (2*Real.pi))
    ((hg.comp Real.continuous_cos).intervalIntegrable (μ:=volume) 0 (2*Real.pi))
  intro x hx
  exact h _ (Real.abs_cos_le_one _)

theorem middle_poly_bounds (a c : ℝ) (ha0 : 0≤a) (ha1 : a≤1) (hc : |c|≤1) :
    |S0 a c|≤11/4 ∧ |V0 a c|≤7*a/4 := by
  have hc2 : c^2≤1 := by
    rw [←sq_abs c]
    simpa using pow_le_pow_left₀ (abs_nonneg _) hc 2
  have ha2 : a^2≤1 := by simpa using pow_le_pow_left₀ ha0 ha1 2
  have ha3a : a^3≤a := by nlinarith only [mul_le_mul_of_nonneg_left ha2 ha0]
  have hS : 0≤S0 a c ∧ S0 a c≤11/4 := by
    unfold S0
    have hprod1 := mul_nonneg (sq_nonneg a) (sq_nonneg c)
    have hprod2 : a^2*c^2≤a^2 := by simpa using mul_le_mul_of_nonneg_left hc2 (sq_nonneg a)
    constructor <;> nlinarith only [ha2,hprod1,hprod2]
  refine ⟨by rw [abs_of_nonneg hS.1]; exact hS.2,?_⟩
  have hcoef : |(4/3)*c^2-5/4|≤5/4 := by
    apply abs_le.mpr
    constructor <;> nlinarith only [sq_nonneg c,hc2]
  unfold V0
  calc
    _ ≤ |a*c/2| + |a^3*c*((4/3)*c^2-5/4)| := abs_add_le _ _
    _ = a* |c|/2+a^3* |c| * |(4/3)*c^2-5/4| := by simp [abs_mul,abs_div,abs_of_nonneg ha0]
    _ ≤ a*1/2+a^3*1*(5/4) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc ha0) (by norm_num)
      · gcongr
    _ ≤ _ := by linarith only [ha3a]

theorem middle_pointwise_upper (a c : ℝ) (ha0 : 0≤a) (ha1 : a≤1) (hc : |c|≤1)
    (hS : |Sf a c-S0 a c|≤|a*c|^6/720)
    (hV : |Vf a c-V0 a c|≤|a*c|^5/80) :
    (Sf a c)^2+8*(Vf a c)^2-4 ≤
      (S0 a c)^2+8*(V0 a c)^2-4+(1/120+281/800)*a^6 := by
  have hca : |a*c|≤a := by
    rw [abs_mul,abs_of_nonneg ha0]
    exact (mul_le_mul_of_nonneg_left hc ha0).trans_eq (mul_one _)
  have hf6 := div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg (a*c)) hca 6) (show (0:ℝ)≤720 by norm_num)
  have hf5 := div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg (a*c)) hca 5) (show (0:ℝ)≤80 by norm_num)
  have hb := middle_poly_bounds a c ha0 ha1 hc
  have eS := square_error_upper (S0 a c) (Sf a c) (11/4) (a^6/720) hb.1 (hS.trans hf6)
  have eV := square_error_upper (V0 a c) (Vf a c) (7*a/4) (a^5/80) hb.2 (hV.trans hf5)
  have h12 : a^12≤a^6 := pow_le_pow_of_le_one ha0 ha1 (by norm_num)
  have h10 : a^10≤a^6 := pow_le_pow_of_le_one ha0 ha1 (by norm_num)
  have h6 := pow_nonneg ha0 6
  nlinarith only [eS,eV,h12,h10,h6]

theorem last_poly_bounds (c : ℝ) (hc : |c|≤1) :
    |St c|≤53/24 ∧ |Vt c|≤131/120 := by
  have hp (n : ℕ) : |c|^n≤1 := by simpa using pow_le_pow_left₀ (abs_nonneg c) hc n
  have hc2 : c^2≤1 := by simpa [sq_abs] using hp 2
  have hc4 : c^4≤1 := by
    have h := hp 4
    rw [(Even.pow_abs (by decide : Even (4:ℕ)) c)] at h
    exact h
  have hS0 : 0≤St c := by unfold St; positivity
  refine ⟨by rw [abs_of_nonneg hS0]; unfold St; linarith only [hc2,hc4],?_⟩
  unfold Vt
  calc
    _ ≤ |-c/8+(23/24)*c^3| + |c^5/120| := abs_add_le _ _
    _ ≤ |-c/8| + |(23/24)*c^3| + |c^5/120| :=
      add_le_add_right (abs_add_le _ _) _
    _ = |c|/8+(23/24)* |c|^3+|c|^5/120 := by
      norm_num [abs_div,abs_mul,abs_pow]
    _ ≤ _ := by linarith only [hc,hp 3,hp 5]

theorem last_pointwise_upper (c : ℝ) (hc : |c|≤1)
    (hS : |Slast c-St c|≤1/360) (hV : |Vlast c-Vt c|≤1/5040) :
    (Slast c)^2+8*(Vlast c)^2-4≤(St c)^2+8*(Vt c)^2-4+5/360+18/5040 := by
  have hb := last_poly_bounds c hc
  have eS := square_error_upper (St c) (Slast c) (53/24) (1/360) hb.1 hS
  have eV := square_error_upper (Vt c) (Vlast c) (131/120) (1/5040) hb.2 hV
  linarith only [eS,eV]

/-- Exact mean over actual angular cosine; the alternating Taylor tail
bounds from the original manuscript remain explicit analytic inputs. -/
theorem actual_middle_avg_bound (a : ℝ) (ha0 : 0≤a) (ha1 : a≤1)
    (hS : ∀ c, |c|≤1 → |Sf a c-S0 a c|≤|a*c|^6/720)
    (hV : ∀ c, |c|≤1 → |Vf a c-V0 a c|≤|a*c|^5/80) :
    Fmid a≤-7*a^4/16+25*a^6/36+(1/120+281/800)*a^6 := by
  unfold Fmid
  have hh := avg_mono_cos (f:=fun c => (Sf a c)^2+8*(Vf a c)^2-4)
    (g:=fun c => (S0 a c)^2+8*(V0 a c)^2-4+(1/120+281/800)*a^6)
    (by unfold Sf Vf; fun_prop) (by unfold S0 V0; fun_prop)
    (fun c hc => middle_pointwise_upper a c ha0 ha1 hc (hS c hc) (hV c hc))
  rw [avg_add (by unfold S0 V0; fun_prop) continuous_const,actual_middle_polynomial_mean,avg_const] at hh
  exact hh

theorem actual_last_avg_bound
    (hS : ∀ c, |c|≤1 → |Slast c-St c|≤1/360)
    (hV : ∀ c, |c|≤1 → |Vlast c-Vt c|≤1/5040) : Flast<13/50 := by
  unfold Flast
  have hh := avg_mono_cos (f:=fun c => (Slast c)^2+8*(Vlast c)^2-4)
    (g:=fun c => (St c)^2+8*(Vt c)^2-4+(5/360+18/5040))
    (by unfold Slast Vlast; fun_prop) (by unfold St Vt; fun_prop)
    (fun c hc => (last_pointwise_upper c hc (hS c hc) (hV c hc)).trans_eq (by ring))
  rw [avg_add (by unfold St Vt; fun_prop) continuous_const,actual_last_polynomial_mean,avg_const] at hh
  linarith only [hh]

def Iactual : ℝ := ∫ a in 0..1, Fmid a/a^3

theorem actual_middle_integral_bound
    (hS : ∀ a, 0≤a → a≤1 → ∀ c, |c|≤1 → |Sf a c-S0 a c|≤|a*c|^6/720)
    (hV : ∀ a, 0≤a → a≤1 → ∀ c, |c|≤1 → |Vf a c-V0 a c|≤|a*c|^5/80)
    (hi : IntervalIntegrable (fun a => Fmid a/a^3) volume 0 1) : Iactual<1/20 := by
  let G := fun a : ℝ => (-7/16)*a+(25/36+1/120+281/800)*a^3
  have hg : IntervalIntegrable G volume 0 1 := by apply Continuous.intervalIntegrable; unfold G; fun_prop
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0:ℝ)≤1) hi hg
    (fun a ha => by
      have hh := actual_middle_avg_bound a ha.1.le ha.2.le (hS a ha.1.le ha.2.le) (hV a ha.1.le ha.2.le)
      apply (div_le_iff₀ (pow_pos ha.1 3)).mpr
      unfold G
      nlinarith only [hh])
  have hG : (∫ a in 0..1,G a)= -13/288+(1/120+281/800)/4 := by
    unfold G
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    norm_num [integral_pow]
  unfold Iactual
  rw [hG] at h
  linarith only [h]

theorem actual_three_segment_limit_sign (hI : Iactual<1/20) (hF : Flast<13/50) :
    (4/32-1)+2*Iactual+Flast < -(103/200) := by linarith only [hI,hF]

#print axioms middle_pointwise_upper
#print axioms last_pointwise_upper
#print axioms actual_middle_avg_bound
#print axioms actual_last_avg_bound
#print axioms actual_middle_integral_bound
#print axioms actual_three_segment_limit_sign
end OseenFlat
