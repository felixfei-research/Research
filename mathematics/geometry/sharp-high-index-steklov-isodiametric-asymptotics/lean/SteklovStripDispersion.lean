import SteklovStripModes
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The two true positive longitudinal dispersion branches;
ordinary IVT proves the inverse roots used in the strip witness. -/
noncomputable section
open Set

namespace SharpSteklov

def evenRatio (x : ℝ) : ℝ := Real.sinh x / Real.cosh x
def evenDisp (x : ℝ) : ℝ := x * evenRatio x
def oddDisp (x : ℝ) : ℝ := (x * Real.cosh x) / Real.sinh x

theorem evenRatio_continuous : Continuous evenRatio :=
  Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')

theorem hasDerivAt_evenRatio (x : ℝ) :
    HasDerivAt evenRatio (1 / Real.cosh x^2) x := by
  have hd := (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have e : Real.cosh x*Real.cosh x - Real.sinh x*Real.sinh x = 1 := by
    simpa only [pow_two] using Real.cosh_sq_sub_sinh_sq x
  rw [e] at hd
  exact hd

theorem evenRatio_strictMono : StrictMono evenRatio :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_evenRatio x).deriv]
    positivity

theorem evenRatio_positive {x : ℝ} (hx : 0 < x) : 0 < evenRatio x :=
  div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

theorem evenDisp_strictMonoOn : StrictMonoOn evenDisp (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hxy' : x*evenRatio x < y*evenRatio x :=
    mul_lt_mul_of_pos_right hxy (evenRatio_positive hx')
  exact hxy'.trans_le (mul_le_mul_of_nonneg_left (evenRatio_strictMono hxy).le hy'.le)

theorem evenDisp_exists_root {s : ℝ} (hs : 0 < s) :
    ∃ x : ℝ, 0 < x ∧ evenDisp x = s := by
  let a := evenRatio 1
  have ha : 0 < a := evenRatio_positive zero_lt_one
  let b := 1 + s/a
  have hb : 1 < b := by dsimp [b]; linarith [div_pos hs ha]
  have hb0 : 0 ≤ b := le_trans zero_le_one hb.le
  have h0 : evenDisp 0 = 0 := by simp [evenDisp]
  have hk : s ≤ evenDisp b := by
    have hRatio : a ≤ evenRatio b := (evenRatio_strictMono hb).le
    calc
      s = (s/a)*a := (div_mul_cancel₀ _ ha.ne').symm
      _ ≤ b*a := mul_le_mul_of_nonneg_right (by dsimp [b]; linarith) ha.le
      _ ≤ evenDisp b := mul_le_mul_of_nonneg_left hRatio hb0
  have hc : Continuous evenDisp := continuous_id.mul evenRatio_continuous
  have hLow : evenDisp 0 ≤ s := by simpa only [h0] using hs.le
  have e : s ∈ Icc (evenDisp 0) (evenDisp b) := ⟨hLow,hk⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hb0 hc.continuousOn e
  have hxne : x ≠ 0 := by
    intro h
    rw [h,h0] at he
    exact hs.ne' he.symm
  exact ⟨x,lt_of_le_of_ne hx.1 hxne.symm,he⟩

theorem oddDisp_continuousOn : ContinuousOn oddDisp (Ioi 0) :=
  (continuous_id.mul Real.continuous_cosh).continuousOn.div Real.continuous_sinh.continuousOn
    (fun _ hx => (Real.sinh_pos_iff.mpr hx).ne')

theorem hasDerivAt_oddDisp {x : ℝ} (hx : 0 < x) :
    HasDerivAt oddDisp ((Real.cosh x*Real.sinh x-x) / Real.sinh x^2) x := by
  have hid : HasDerivAt (fun y : ℝ => y*Real.cosh y)
      (1*Real.cosh x+x*Real.sinh x) x := (hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)
  have hd := hid.fun_div (Real.hasDerivAt_sinh x) (Real.sinh_pos_iff.mpr hx).ne'
  have e : (1*Real.cosh x+x*Real.sinh x)*Real.sinh x -
      (x*Real.cosh x)*Real.cosh x = Real.cosh x*Real.sinh x-x := by
    calc
      _ = Real.cosh x*Real.sinh x - x*(Real.cosh x^2-Real.sinh x^2) := by ring
      _ = _ := by rw [Real.cosh_sq_sub_sinh_sq, mul_one]
  simpa only [e] using hd

theorem oddDisp_strictMonoOn : StrictMonoOn oddDisp (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) oddDisp_continuousOn
  intro x hx
  have hx' : 0 < x := by simpa only [interior_Ioi] using hx
  have hs : 0 < 2*x := mul_pos (by norm_num) hx'
  have h := Real.sinh_sub_id_strictMono hs
  simp only [Real.sinh_zero,sub_zero,Real.sinh_two_mul] at h
  rw [(hasDerivAt_oddDisp hx').deriv]
  apply div_pos
  · nlinarith
  · exact sq_pos_of_ne_zero (Real.sinh_pos_iff.mpr hx').ne'

theorem self_lt_oddDisp {x : ℝ} (hx : 0 < x) : x < oddDisp x := by
  have h : Real.sinh x < Real.cosh x := by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-x)]
  apply (lt_div_iff₀ (Real.sinh_pos_iff.mpr hx)).2
  exact mul_lt_mul_of_pos_left h hx

theorem oddDisp_le_self_add_one {x : ℝ} (hx : 0 < x) : oddDisp x ≤ x+1 := by
  have c : Real.cosh x * Real.exp x = (Real.exp (2*x)+1)/2 := by
    calc
      _ = (Real.exp x*Real.exp x + Real.exp x*Real.exp (-x))/2 := by rw [Real.cosh_eq]; ring
      _ = _ := by rw [← Real.exp_add x x,← Real.exp_add x (-x),add_neg_cancel,Real.exp_zero,two_mul]
  have s : Real.sinh x * Real.exp x = (Real.exp (2*x)-1)/2 := by
    calc
      _ = (Real.exp x*Real.exp x - Real.exp x*Real.exp (-x))/2 := by rw [Real.sinh_eq]; ring
      _ = _ := by rw [← Real.exp_add x x,← Real.exp_add x (-x),add_neg_cancel,Real.exp_zero,two_mul]
  have hE : 2*x + 1 ≤ Real.exp (2*x) := by
    simpa only [add_comm] using Real.add_one_le_exp (2*x)
  change (x * Real.cosh x) / Real.sinh x ≤ x+1
  apply (div_le_iff₀ (Real.sinh_pos_iff.mpr hx)).2
  apply (mul_le_mul_iff_right₀ (Real.exp_pos x)).mp
  calc
    Real.exp x * (x * Real.cosh x) = x*((Real.exp (2*x)+1)/2) := by rw [← c]; ring
    _ ≤ (x+1)*((Real.exp (2*x)-1)/2) := by nlinarith [hE]
    _ = Real.exp x * ((x+1)*Real.sinh x) := by rw [← s]; ring

theorem oddDisp_exists_root {s : ℝ} (hs : 1 < s) :
    ∃ x : ℝ, 0 < x ∧ oddDisp x = s := by
  let a := (s-1)/2
  let b := s+1
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hLow : oddDisp a ≤ s := (oddDisp_le_self_add_one ha).trans (by dsimp [a]; linarith)
  have hHigh : s ≤ oddDisp b :=
    (by dsimp [b]; linarith : s ≤ b).trans (self_lt_oddDisp (ha.trans_le hab)).le
  have hCont : ContinuousOn oddDisp (Icc a b) :=
    oddDisp_continuousOn.mono (fun x hx => ha.trans_le hx.1)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hab hCont ⟨hLow,hHigh⟩
  exact ⟨x,ha.trans_le hx.1,he⟩

def stripRootEven (s : ℝ) : ℝ :=
  if hs : 0 < s then Classical.choose (evenDisp_exists_root hs) else 0

def stripRootOdd (s : ℝ) : ℝ :=
  if hs : 1 < s then Classical.choose (oddDisp_exists_root hs) else 0

theorem stripRootEven_spec {s : ℝ} (hs : 0 < s) :
    0 < stripRootEven s ∧ evenDisp (stripRootEven s) = s := by
  rw [stripRootEven,dif_pos hs]
  exact Classical.choose_spec (evenDisp_exists_root hs)

theorem stripRootOdd_spec {s : ℝ} (hs : 1 < s) :
    0 < stripRootOdd s ∧ oddDisp (stripRootOdd s) = s := by
  rw [stripRootOdd,dif_pos hs]
  exact Classical.choose_spec (oddDisp_exists_root hs)

theorem stripRootOdd_zero {s : ℝ} (hs : ¬ 1 < s) : stripRootOdd s = 0 := by
  rw [stripRootOdd,dif_neg hs]

def stripCountProfile (s : ℝ) : ℝ := (stripRootEven s + stripRootOdd s)/s

theorem even_mode_scaled (L h : ℝ) (n : ℕ) :
    stripModeEigen L h (n,false) * h = evenDisp (longfreq L n*h) := by
  simp [stripModeEigen,stripBranch_eq,evenDisp,evenRatio,Real.tanh_eq_sinh_div_cosh]
  ring

theorem odd_mode_scaled (L h : ℝ) (n : ℕ) :
    stripModeEigen L h (n,true) * h = oddDisp (longfreq L n*h) := by
  simp [stripModeEigen,stripBranch_eq,oddDisp,div_eq_mul_inv]
  ring

end SharpSteklov
