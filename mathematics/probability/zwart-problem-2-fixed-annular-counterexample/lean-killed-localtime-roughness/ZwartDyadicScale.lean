import ZwartDyadic
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ZwartRough

theorem dyadic_rpow_zero {s : ℝ} (hs : 0<s) :
    Tendsto (fun n => (dyadic n)^s) atTop (𝓝 0) := by
  have hh : ContinuousAt (fun u : ℝ=>u^s) 0 :=
    Real.continuousAt_rpow_const _ _ (Or.inr hs.le)
  simpa only [Function.comp_def,Real.zero_rpow hs.ne'] using hh.tendsto.comp dyadic_zero

/-- The printed asymptotic of W at zero and local Lipschitz continuity at x
imply all bounds used in the signed matrix argument, and the lower threshold. -/
theorem physical_dyadic_scale (W : ℝ→ℝ) {x s k L : ℝ}
    (hA : 0<W x) (h0 : 0<s) (h1 : s<1) (hk : 0<k) (hL : 0≤L)
    (hAsym : Tendsto (fun h=>W h/h^s) (𝓝[>] 0) (𝓝 k))
    (hLip : ∀ᶠ h : ℝ in 𝓝[>] 0, |W (x+h)-W x|≤L*h) :
    ∃ a>0, ∀ᶠ n : ℕ in atTop,
      0<W (dyadic n) ∧ W (dyadic n)≤W x ∧ |W (x+dyadic n)-W x|≤W (dyadic n) ∧
      a*(dyadic n)^(s/2) ≤ Real.sqrt (W x*W (dyadic n))/2 := by
  have hD : Tendsto dyadic atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨dyadic_zero,Eventually.of_forall (fun n => dyadic_pos n)⟩
  have hRat := hAsym.comp hD
  have hq : Tendsto (fun n=>W (dyadic n)) atTop (𝓝 0) := by
    have e : (fun n=>W (dyadic n)) = fun n=> (W (dyadic n)/(dyadic n)^s)*(dyadic n)^s := by
      funext n
      exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos (dyadic_pos n) s).ne').symm
    rw [e]
    simpa only [mul_zero] using hRat.mul (dyadic_rpow_zero h0)
  have hLo := hRat.eventually_const_lt (by linarith : k/2<k)
  have hHi := hq.eventually_lt_const hA
  have hlip := hD.eventually hLip
  have hP : Tendsto (fun n=>L*(dyadic n)^(1-s)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (dyadic_rpow_zero (sub_pos.mpr h1))
  have hK := hP.eventually_lt_const (by linarith : 0<k/2)
  refine ⟨Real.sqrt (W x*(k/2))/2,by positivity,?_⟩
  filter_upwards [hLo,hHi,hlip,hK] with n hn1 hn2 hn3 hn4
  have hDn := dyadic_pos n
  have hd : 0<(dyadic n)^s := Real.rpow_pos_of_pos hDn _
  have hb : k/2*(dyadic n)^s<W (dyadic n) := (lt_div_iff₀ hd).mp hn1
  refine ⟨(by positivity : 0<k/2*(dyadic n)^s).trans hb,hn2.le,?_,?_⟩
  · have hh : L*dyadic n=(L*(dyadic n)^(1-s))*(dyadic n)^s := by
      rw [mul_assoc,←Real.rpow_add hDn,sub_add_cancel,Real.rpow_one]
    exact hn3.trans ((hh.trans_lt (mul_lt_mul_of_pos_right hn4 hd)).trans hb).le
  · have e : Real.sqrt (W x*(k/2))/2*(dyadic n)^(s/2) =
         Real.sqrt (W x*(k/2*(dyadic n)^s))/2 := by
      rw [←mul_assoc (W x), Real.sqrt_mul (by positivity : 0≤W x*(k/2)),
        Real.sqrt_eq_rpow ((dyadic n)^s),←Real.rpow_mul hDn.le,show s*(1/2:ℝ)=s/2 by ring]
      ring
    rw [e]
    gcongr

end ZwartRough
