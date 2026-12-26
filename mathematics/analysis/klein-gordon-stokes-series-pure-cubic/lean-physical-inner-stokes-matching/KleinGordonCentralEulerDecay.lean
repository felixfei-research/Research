import KleinGordonDecayPrimitiveInverse

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
set_option maxHeartbeats 1800000

theorem inverse_square_deriv (x : ℝ) (hx : x≠0) :
    HasDerivAt (fun t : ℝ=>(t^2)⁻¹) (-2*(x^3)⁻¹) x := by
  have h := (hasDerivAt_pow 2 x).inv (pow_ne_zero _ hx)
  convert h using 1
  push_cast
  field_simp <;> ring

theorem inverse_cube_deriv (x : ℝ) (hx : x≠0) :
    HasDerivAt (fun t : ℝ=>(t^3)⁻¹) (-3*(x^4)⁻¹) x := by
  have h := (hasDerivAt_pow 3 x).inv (pow_ne_zero _ hx)
  convert h using 1
  push_cast
  field_simp <;> ring

/-- Exact decay inverse estimate for the central Euler operator
d''−6 x⁻² d on a real half-ray. Both homogeneous modes x³ and x⁻² are
excluded by the prescribed d=O(x⁻³), d'=O(x⁻⁴) normalization. -/
theorem central_euler_decay_bound (d d1 f : ℝ→ℂ) (R M F : ℝ)
    (hR : 0<R) (hM : 0≤M) (hF : 0≤F)
    (hCont : ContinuousOn f (Ioi R))
    (hD : ∀ t>R, HasDerivAt d (d1 t) t)
    (hD1 : ∀ t>R, HasDerivAt d1 (((6/t^2:ℝ):ℂ)*d t+f t) t)
    (hd : ∀ t>R,‖d t‖≤M/t^3) (hd1 : ∀ t>R,‖d1 t‖≤M/t^4)
    (hf : ∀ t>R,‖f t‖≤F/t^5) :
    ∀ x>R,‖d x‖≤7*F/(30*x^3) := by
  let A : ℝ→ℂ := fun t=>((t^2)⁻¹:ℝ) • d1 t + (2*(t^3)⁻¹:ℝ) • d t
  let B : ℝ→ℂ := fun t=>(t^3:ℝ) • d1 t - (3*t^2:ℝ) • d t
  let A' : ℝ→ℂ := fun t=>((t^2)⁻¹:ℝ) • f t
  let B' : ℝ→ℂ := fun t=>(t^3:ℝ) • f t
  have hA (t : ℝ) (ht : R<t) : HasDerivAt A (A' t) t := by
    have htp := hR.trans ht
    have ha := (inverse_square_deriv t htp.ne').smul (hD1 t ht)
    have hb := ((inverse_cube_deriv t htp.ne').const_mul 2).smul (hD t ht)
    have h := ha.add hb
    convert h using 1
    simp only [A',RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_eq_mul]
    push_cast
    have htc : (t:ℂ)≠0 := by exact_mod_cast htp.ne'
    field_simp [htc] <;> push_cast <;> ring_nf <;> simp
  have hB (t : ℝ) (ht : R<t) : HasDerivAt B (B' t) t := by
    have ha := (hasDerivAt_pow 3 t).smul (hD1 t ht)
    have hb := ((hasDerivAt_pow 2 t).const_mul 3).smul (hD t ht)
    have h := ha.sub hb
    convert h using 1
    simp only [B',RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_eq_mul]
    push_cast
    have htc : (t:ℂ)≠0 := by exact_mod_cast (hR.trans ht).ne'
    field_simp [htc] <;> push_cast <;> ring_nf <;> simp
  have hAT : Tendsto A atTop (nhds 0) := by
    apply tendsto_zero_of_inverse_power_bound A R (3*M) (-6) (by norm_num)
    intro t ht
    have htp : 0<t := hR.trans ht
    have he := norm_add_le (((t^2)⁻¹:ℝ) • d1 t) ((2*(t^3)⁻¹:ℝ) • d t)
    unfold A
    refine he.trans ?_
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(t^2)⁻¹),abs_of_nonneg (by positivity : 0≤2*(t^3)⁻¹)]
    calc
      _ ≤ (t^2)⁻¹*(M/t^4)+(2*(t^3)⁻¹)*(M/t^3) :=
        add_le_add (mul_le_mul_of_nonneg_left (hd1 t ht) (by positivity)) (mul_le_mul_of_nonneg_left (hd t ht) (by positivity))
      _ = _ := by rw [Real.rpow_neg_ofNat];simp only [zpow_neg,zpow_natCast];field_simp <;> ring
  have hBT : Tendsto B atTop (nhds 0) := by
    apply tendsto_zero_of_inverse_power_bound B R (4*M) (-1) (by norm_num)
    intro t ht
    have htp : 0<t := hR.trans ht
    have he := norm_sub_le ((t^3:ℝ) • d1 t) ((3*t^2:ℝ) • d t)
    unfold B
    refine he.trans ?_
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤t^3),abs_of_nonneg (by positivity : 0≤3*t^2)]
    calc
      _ ≤ t^3*(M/t^4)+(3*t^2)*(M/t^3) :=
        add_le_add (mul_le_mul_of_nonneg_left (hd1 t ht) (by positivity)) (mul_le_mul_of_nonneg_left (hd t ht) (by positivity))
      _ = _ := by rw [Real.rpow_neg_one];field_simp <;> ring
  intro x hx
  have hxp := hR.trans hx
  have hAc : ContinuousOn A' (Ici x) := by
    apply ContinuousOn.smul
    · apply ((continuous_id.pow 2).continuousOn.inv₀ _)
      exact fun t ht=>pow_ne_zero _ (hxp.trans_le ht).ne'
    · exact hCont.mono (fun t ht=>show R<t from hx.trans_le ht)
  have hBc : ContinuousOn B' (Ici x) := (continuous_id.pow 3).continuousOn.smul (hCont.mono (fun t ht=>show R<t from hx.trans_le ht))
  have hAbound : ∀ t∈Ici x,‖A' t‖≤F*t^(-7:ℝ) := by
    intro t ht
    have htp : 0<t := hxp.trans_le ht
    unfold A'
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hf t (hx.trans_le ht)) (by positivity)).trans_eq ?_
    rw [Real.rpow_neg_ofNat];simp only [zpow_neg,zpow_natCast];field_simp <;> ring
  have hBbound : ∀ t∈Ici x,‖B' t‖≤F*t^(-2:ℝ) := by
    intro t ht
    have htp : 0<t := hxp.trans_le ht
    unfold B'
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hf t (hx.trans_le ht)) (by positivity)).trans_eq ?_
    rw [Real.rpow_neg_ofNat];simp only [zpow_neg,zpow_natCast];field_simp <;> ring
  have hAi := decaying_primitive_power_bound A A' x (-7) F hxp (by norm_num) hF hAc
    (fun t ht=>hA t (hx.trans_le ht)) hAT hAbound
  have hBi := decaying_primitive_power_bound B B' x (-2) F hxp (by norm_num) hF hBc
    (fun t ht=>hB t (hx.trans_le ht)) hBT hBbound
  have hAi' : ‖A x‖≤F/(6*x^6) := by
    refine hAi.trans_eq ?_
    rw [show (-7:ℝ)+1= -6 by norm_num,Real.rpow_neg_ofNat]
    simp only [zpow_neg,zpow_natCast]
    field_simp
  have hBi' : ‖B x‖≤F/x := by
    refine hBi.trans_eq ?_
    rw [show (-2:ℝ)+1= -1 by norm_num,Real.rpow_neg_one]
    ring
  have he : (5:ℂ)*d x=(x^3:ℝ) • A x-((x^2)⁻¹:ℝ) • B x := by
    unfold A B
    simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_eq_mul]
    push_cast
    have hxc : (x:ℂ)≠0 := by exact_mod_cast hxp.ne'
    field_simp [hxc] <;> ring
  have hnorm := norm_sub_le ((x^3:ℝ) • A x) (((x^2)⁻¹:ℝ) • B x)
  rw [←he,norm_mul] at hnorm
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤x^3),abs_of_nonneg (by positivity : 0≤(x^2)⁻¹)] at hnorm
  have hh : 5*‖d x‖≤ x^3*(F/(6*x^6))+(x^2)⁻¹*(F/x) := by
    have h := hnorm.trans (add_le_add (mul_le_mul_of_nonneg_left hAi' (by positivity)) (mul_le_mul_of_nonneg_left hBi' (by positivity)))
    simpa using h
  have heq : x^3*(F/(6*x^6))+(x^2)⁻¹*(F/x) = 5*(7*F/(30*x^3)) := by field_simp;ring
  rw [heq] at hh
  linarith

end KGActual
#print axioms KGActual.central_euler_decay_bound
