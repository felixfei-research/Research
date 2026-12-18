import BBMAngularOrlicz
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace BBMAngular

theorem denom_growth_comparison (L L' : ℝ→ℝ)
    (C Y : ℝ) (hC : 0≤C) (hY : 0<Y)
    (hL : ∀ y≥Y,0<L y) (hDeriv : ∀ y≥Y,HasDerivAt L (L' y) y)
    (hCtrl : ∀ y≥Y,|L' y|≤C*L y/y) :
    ∀ x≥Y,∀ y≥x,L y≤L x*(y/x)^C := by
  let f := fun z : ℝ=>C*Real.log z-Real.log (L z)
  have hd (z : ℝ) (hz : Y≤z) :
      HasDerivAt f (C/z - L' z/L z) z := by
    have hp : 0<z := hY.trans_le hz
    have h1 := (Real.hasDerivAt_log hp.ne').const_mul C
    have h2 := (Real.hasDerivAt_log (hL _ hz).ne').comp z (hDeriv _ hz)
    convert h1.sub h2 using 1 <;> simp [div_eq_mul_inv, mul_comm]
  have hMono : MonotoneOn f (Ici Y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici Y)
    · exact fun z hz=>(hd z hz).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun z hz=>(hd z (show Y≤z from hz.le)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro z hz
      rw [(hd z hz.le).deriv,sub_nonneg]
      refine (div_le_iff₀ (hL _ hz.le)).mpr ?_
      exact (le_abs_self _).trans ((hCtrl _ hz.le).trans_eq (by ring))
  intro x hx y hy
  have hx0 := hY.trans_le hx
  have hy0 := hx0.trans_le hy
  have hlx := hL x hx
  have hly := hL y (hx.trans hy)
  have hh := hMono hx (hx.trans hy) hy
  have he := Real.exp_le_exp.mpr (show Real.log (L y) ≤ Real.log (L x)+Real.log (y/x)*C by
    rw [Real.log_div hy0.ne' hx0.ne']
    dsimp [f] at hh
    linarith)
  rwa [Real.exp_log hly,Real.exp_add,Real.exp_log hlx,←Real.rpow_def_of_pos (div_pos hy0 hx0)] at he

end BBMAngular

namespace BBMAngular

theorem scale_orlicz_eventual (p a C Y : ℝ) (hp : 1<p) (ha : 0<a)
    (hC : 0≤C) (hY : 0<Y) (L L' : ℝ→ℝ)
    (hL : ∀ y≥Y,0<L y) (hDeriv : ∀ y≥Y,HasDerivAt L (L' y) y)
    (hCtrl : ∀ y≥Y,|L' y|≤C*L y/y) (hMono : MonotoneOn L (Ici Y)) :
    ∃ B > 0,∀ k > 0,∀ U : ℝ,
      ∀ᶠ t : ℝ in atTop,
        U ≤ k*t^a*(L (Real.log t))^(1/p) ∧
        k^p*t^(a*p)/B ≤ orlicz p L (k*t^a*(L (Real.log t))^(1/p)) := by
  let b := a+C/p+1
  let B := b^C
  have hp0 : 0<p := by linarith
  have hb : 1≤b := by dsimp [b]; exact le_add_of_nonneg_left (add_nonneg ha.le (div_nonneg hC hp0.le))
  have hB : 0<B := Real.rpow_pos_of_pos (zero_lt_one.trans_le hb) _
  refine ⟨B,hB,?_⟩
  intro k hk U
  have hLY := hL Y le_rfl
  let D := L Y / Y^C
  have hD : 0<D := div_pos hLY (Real.rpow_pos_of_pos hY _)
  let R := k*D^(1/p)
  have hR : 0<R := mul_pos hk (Real.rpow_pos_of_pos hD _)
  have hGrow : Tendsto (fun t : ℝ=>k*(L Y)^(1/p)*t^a) atTop atTop :=
    (tendsto_rpow_atTop ha).const_mul_atTop
      (mul_pos hk (Real.rpow_pos_of_pos hLY _))
  filter_upwards [eventually_ge_atTop (max (Real.exp Y) (max 1 (Real.exp 1+R))),
    hGrow.eventually (eventually_ge_atTop (max U (Real.exp Y)))] with t ht hSmall
  have ht1 : 1≤t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have ht0 : 0<t := zero_lt_one.trans_le ht1
  have hLog : Y≤Real.log t := by
    have h := Real.log_le_log (Real.exp_pos Y) ((le_max_left _ _).trans ht)
    rwa [Real.log_exp] at h
  let m := k*t^a*(L (Real.log t))^(1/p)
  have hLt := hL _ hLog
  have hm : 0<m := by dsimp [m]; positivity
  have hBig : max U (Real.exp Y)≤m := hSmall.trans (by
    change k*L Y^(1/p)*t^a ≤ m
    unfold m
    rw [mul_right_comm k ((L Y)^(1/p)) (t^a)]
    gcongr
    exact hMono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hLog) hLog)
  refine ⟨(le_max_left _ _).trans hBig,?_⟩
  have hgrow := denom_growth_comparison L L' C Y hC hY hL hDeriv hCtrl Y le_rfl (Real.log t) hLog
  have hlog0 : 0<Real.log t := hY.trans_le hLog
  have hLupper : L (Real.log t)≤D*t^C := by
    have h := hgrow.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity : (0:ℝ)≤Real.log t/Y)
        (div_le_div_of_nonneg_right (show Real.log t≤t by linarith [Real.log_le_sub_one_of_pos ht0]) hY.le) hC) hLY.le)
    rw [Real.div_rpow ht0.le hY.le] at h
    exact h.trans_eq (by dsimp [D]; ring)
  have hmU : m≤R*t^(a+C/p) := by
    have h := Real.rpow_le_rpow hLt.le hLupper (by positivity : 0≤1/p)
    rw [Real.mul_rpow hD.le (Real.rpow_nonneg ht0.le _),←Real.rpow_mul ht0.le] at h
    have hh := mul_le_mul_of_nonneg_left h (by positivity : 0≤k*t^a)
    dsimp [m,R]
    rw [show C*(1/p)=C/p by ring] at hh
    rw [Real.rpow_add ht0]
    exact hh.trans_eq (by ring)
  have htp : 1≤t^(a+C/p) := Real.one_le_rpow ht1 (by positivity)
  have htR : Real.exp 1+R≤t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have harg : Real.exp 1 + m≤t^b := by
    rw [show b=(a+C/p)+1 by rfl,Real.rpow_add ht0,Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_right htR (show 0≤t^(a+C/p) by positivity),
      mul_le_mul_of_nonneg_left htp (Real.exp_pos (1:ℝ)).le]
  let y := Real.log t
  let z := Real.log (Real.exp 1+m)
  have hzlo : Y≤z := by
    have hh : Real.exp Y ≤ m := (le_max_right _ _).trans hBig
    have hh' := Real.log_le_log (Real.exp_pos Y) (show Real.exp Y≤Real.exp 1+m by linarith [Real.exp_pos (1:ℝ)])
    rwa [Real.log_exp] at hh'
  have hz : z≤b*y := by
    have hh := Real.log_le_log (by positivity : 0<Real.exp 1+m) harg
    rwa [Real.log_rpow ht0] at hh
  have hyz : y≤b*y := by nlinarith
  have hden : L z≤B*L y := by
    have h1 := hMono (mem_Ici.mpr hzlo) (mem_Ici.mpr (hLog.trans hyz)) hz
    have h2 := denom_growth_comparison L L' C Y hC hY hL hDeriv hCtrl y hLog (b*y) hyz
    have he : (b*y)/y=b := mul_div_cancel_right₀ _ hlog0.ne'
    rw [he] at h2
    exact h1.trans (by simpa [B,mul_comm] using h2)
  have hmexact : m^p=k^p*t^(a*p)*L y := by
    dsimp [m,y]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hLt.le _),
      Real.mul_rpow hk.le (Real.rpow_nonneg ht0.le _),←Real.rpow_mul ht0.le,
      ←Real.rpow_mul hLt.le,show 1/p*p=1 by field_simp,Real.rpow_one]
  change k^p*t^(a*p)/B ≤ m^p/L z
  rw [hmexact]
  have hden0 : 0<L z := hL _ hzlo
  apply (le_div_iff₀ hden0).mpr
  apply (div_mul_eq_mul_div _ _ _).le.trans
  apply (div_le_iff₀ hB).mpr
  nlinarith [mul_le_mul_of_nonneg_left hden (show 0≤k^p*t^(a*p) by positivity)]

#print axioms scale_orlicz_eventual
end BBMAngular
