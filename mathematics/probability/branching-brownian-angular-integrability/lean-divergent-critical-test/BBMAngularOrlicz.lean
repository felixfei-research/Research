import BBMAngularDivergenceProb
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace BBMAngular

def orlicz (p : ℝ) (L : ℝ→ℝ) (x : ℝ) : ℝ :=
  x^p / L (Real.log (Real.exp 1+x))

def logRatio (p : ℝ) (L : ℝ→ℝ) (x : ℝ) : ℝ :=
  (p-1)*Real.log x-Real.log (L (Real.log (Real.exp 1+x)))

theorem log_argument_pos (x : ℝ) (hx : 0≤x) : 0<Real.log (Real.exp 1+x) := by
  apply Real.log_pos
  linarith [Real.one_lt_exp_iff.mpr (show (0:ℝ)<1 by norm_num)]

theorem orlicz_ratio_eq_exp (p : ℝ) (L : ℝ→ℝ) {x : ℝ} (hx : 0<x)
    (hL : 0<L (Real.log (Real.exp 1+x))) :
    orlicz p L x/x=Real.exp (logRatio p L x) := by
  unfold orlicz logRatio
  rw [Real.exp_sub,Real.exp_log hL,mul_comm (p-1),←Real.rpow_def_of_pos hx,Real.rpow_sub hx,Real.rpow_one]
  ring

theorem orlicz_ratio_monotone_eventually (p : ℝ) (hp : 1<p) (L L' : ℝ→ℝ)
    (C Y : ℝ) (hC : 0≤C) (hY : 0<Y)
    (hL : ∀ y≥Y,0<L y) (hDeriv : ∀ y≥Y,HasDerivAt L (L' y) y)
    (hCtrl : ∀ y≥Y,|L' y|≤C*L y/y) :
    ∃ U > 0, (∀ x≥U,0<orlicz p L x) ∧ MonotoneOn (fun x=>orlicz p L x/x) (Ici U) := by
  let R := max Y (C/(p-1)+1)
  let U := Real.exp R
  have hU : 0<U := Real.exp_pos _
  have hR : C/(p-1)≤R := (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)).trans (le_max_right _ _)
  have hYP (x : ℝ) (hx : U≤x) : Y≤Real.log (Real.exp 1+x) := by
    have hLog := Real.log_le_log hU (show U≤Real.exp 1+x by linarith [Real.exp_pos (1:ℝ)])
    rw [Real.log_exp] at hLog
    exact (le_max_left _ _).trans hLog
  have hLog (x : ℝ) (hx : U≤x) : HasDerivAt (logRatio p L)
      ((p-1)/x - L' (Real.log (Real.exp 1+x))/(L (Real.log (Real.exp 1+x))*(Real.exp 1+x))) x := by
    have hx0 : 0<x := hU.trans_le hx
    have he : 0<Real.exp 1+x := by positivity
    have h0 := (hasDerivAt_const x (Real.exp 1)).add (hasDerivAt_id x)
    have h1 := (Real.hasDerivAt_log he.ne').comp x h0
    have h2 := (hDeriv _ (hYP x hx)).comp x h1
    have h3 := (Real.hasDerivAt_log (hL _ (hYP x hx)).ne').comp x h2
    have ha := (Real.hasDerivAt_log hx0.ne').const_mul (p-1)
    convert ha.sub h3 using 1 <;> simp [Function.comp_def, div_eq_mul_inv, mul_inv] <;> ring
  have hMon : MonotoneOn (logRatio p L) (Ici U) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici U)
    · exact fun x hx=>(hLog x hx).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun x hx=>(hLog x (show U≤x from hx.le)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      have hx0 : 0<x := hU.trans hx
      rw [(hLog x hx.le).deriv,sub_nonneg]
      let z := Real.log (Real.exp 1+x)
      have hzY : Y≤z := hYP x hx.le
      have hz : 0<z := hY.trans_le hzY
      have hl : 0<L z := hL z hzY
      have he : 0<Real.exp 1+x := by positivity
      have hRz : R≤z := by
        have hh := Real.log_le_log hU (show U≤Real.exp 1+x by
          have hhx : U≤x := hx.le
          linarith [Real.exp_pos (1:ℝ)])
        rwa [Real.log_exp] at hh
      have hc : C≤(p-1)*z := by
        have hh := (div_le_iff₀ (show 0<p-1 by linarith)).mp (hR.trans hRz)
        linarith [mul_comm z (p-1)]
      have hd : L' z ≤ (p-1)*L z := by
        refine (le_abs_self _).trans ((hCtrl z hzY).trans ?_)
        apply (div_le_iff₀ hz).mpr
        nlinarith [mul_le_mul_of_nonneg_right hc hl.le]
      change L' z/(L z*(Real.exp 1+x))≤(p-1)/x
      calc
        _ ≤ ((p-1)*L z)/(L z*(Real.exp 1+x)) :=
          div_le_div_of_nonneg_right hd (by positivity)
        _ = (p-1)/(Real.exp 1+x) := by field_simp
        _ ≤ (p-1)/x := div_le_div_of_nonneg_left (by linarith) hx0 (by linarith [Real.exp_pos (1:ℝ)])
  refine ⟨U,hU,?_,?_⟩
  · intro x hx
    exact div_pos (Real.rpow_pos_of_pos (hU.trans_le hx) _) (hL _ (hYP x hx))
  · intro x hx y hy hxy
    change orlicz p L x/x≤orlicz p L y/y
    rw [orlicz_ratio_eq_exp p L (hU.trans_le hx) (hL _ (hYP x hx)),
        orlicz_ratio_eq_exp p L (hU.trans_le hy) (hL _ (hYP y hy))]
    exact Real.exp_le_exp.mpr (hMon hx hy hxy)

#print axioms orlicz_ratio_monotone_eventually
end BBMAngular
