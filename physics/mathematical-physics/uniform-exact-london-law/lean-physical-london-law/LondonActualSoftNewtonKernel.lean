import LondonActualSignedGreenPointKernel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonSoftCoulomb (δ:ℝ)(x y:E):ℝ:=(Real.sqrt (δ^2+‖y-x‖^2))⁻¹
def londonSoftNewtonGradient (δ:ℝ)(x y:E):E:=(londonSoftCoulomb δ x y)^3 • (y-x)

theorem actual_london_soft_newton_derivative {δ:ℝ}(hd:0<δ)(x y:E):
    HasFDerivAt (londonSoftCoulomb δ x)
      (innerSL ℝ (-londonSoftNewtonGradient δ x y)) y:=by
  have hp:0<δ^2+‖y-x‖^2:=add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) (sq_nonneg _)
  have hs:0<Real.sqrt (δ^2+‖y-x‖^2):=Real.sqrt_pos.2 hp
  have H:=((hasFDerivAt_id y).sub_const x).norm_sq.const_add (δ^2)
  have H1:=H.sqrt hp.ne'
  have H2:=(hasDerivAt_inv hs.ne').comp_hasFDerivAt y H1
  convert H2 using 1
  ext v
  unfold londonSoftNewtonGradient londonSoftCoulomb
  simp [real_inner_smul_left,real_inner_smul_right]
  field_simp [hs.ne']
  <;> ring

theorem actual_london_soft_newton_continuous {δ:ℝ}(hd:0<δ)(x:E):
    Continuous (londonSoftCoulomb δ x) ∧ Continuous (londonSoftNewtonGradient δ x):=by
  have hc:Continuous (fun y:E=>Real.sqrt (δ^2+‖y-x‖^2)):=by fun_prop
  have h0:∀y:E,Real.sqrt (δ^2+‖y-x‖^2)≠0:=fun y=>(Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) (sq_nonneg _))).ne'
  have H:Continuous (londonSoftCoulomb δ x):=hc.inv₀ h0
  refine ⟨H,?_⟩
  unfold londonSoftNewtonGradient
  fun_prop

theorem actual_london_soft_newton_bounds {δ:ℝ}(hd:0<δ)(x y:E):
    0≤londonSoftCoulomb δ x y ∧
      londonSoftCoulomb δ x y≤δ⁻¹ ∧
      ‖londonSoftNewtonGradient δ x y‖≤(δ⁻¹)^2 ∧
      (y≠x→londonSoftCoulomb δ x y≤londonCoulombKernel x y ∧
        ‖londonSoftNewtonGradient δ x y‖≤(londonCoulombKernel x y)^2):=by
  let s:=Real.sqrt (δ^2+‖y-x‖^2)
  have hs:0<s:=Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) (sq_nonneg _))
  have hs2:s^2=δ^2+‖y-x‖^2:=Real.sq_sqrt (by positivity)
  have hds:δ≤s:=by nlinarith only [hs2,sq_nonneg ‖y-x‖,hs,hd]
  have hys:‖y-x‖≤s:=by nlinarith only [hs2,sq_nonneg δ,hs,norm_nonneg (y-x)]
  have hk:londonSoftCoulomb δ x y=s⁻¹:=rfl
  have hG:‖londonSoftNewtonGradient δ x y‖≤(s⁻¹)^2:=by
    unfold londonSoftNewtonGradient
    rw [hk,norm_smul,Real.norm_of_nonneg (by positivity :0≤s⁻¹^3)]
    have H:=mul_le_mul_of_nonneg_left hys (by positivity :0≤s⁻¹^3)
    refine H.trans_eq ?_
    field_simp [hs.ne']
  have hds':s⁻¹≤δ⁻¹:=inv_anti₀ hd hds
  refine ⟨by rw [hk];positivity,by rwa [hk],hG.trans (pow_le_pow_left₀ (inv_nonneg.mpr hs.le) hds' 2),?_⟩
  intro hy
  have hp:0<‖y-x‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have H:s⁻¹≤londonCoulombKernel x y:=by
    unfold londonCoulombKernel
    rw [norm_sub_rev]
    exact inv_anti₀ hp hys
  exact ⟨by rwa [hk],hG.trans (pow_le_pow_left₀ (inv_nonneg.mpr hs.le) H 2)⟩

theorem actual_london_soft_newton_limit (x y:E)(hy:y≠x):
    Tendsto (fun n:ℕ=>londonSoftCoulomb (1/((n:ℝ)+1)) x y) atTop (𝓝 (londonCoulombKernel x y)) ∧
    Tendsto (fun n:ℕ=>londonSoftNewtonGradient (1/((n:ℝ)+1)) x y) atTop (𝓝 (londonNewtonGradient x y)):=by
  have hδ:Tendsto (fun n:ℕ=>(1/((n:ℝ)+1))) atTop (𝓝 (0:ℝ)):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hp:0<‖y-x‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have H:Tendsto (fun n:ℕ=>(1/((n:ℝ)+1))^2+‖y-x‖^2) atTop (𝓝 (‖y-x‖^2)):=by
    simpa using (hδ.pow 2).add_const (‖y-x‖^2)
  have HS:Tendsto (fun n:ℕ=>Real.sqrt ((1/((n:ℝ)+1))^2+‖y-x‖^2)) atTop (𝓝 ‖y-x‖):=by
    simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] using Real.continuous_sqrt.continuousAt.tendsto.comp H
  have HK:Tendsto (fun n:ℕ=>londonSoftCoulomb (1/((n:ℝ)+1)) x y) atTop (𝓝 (londonCoulombKernel x y)):=by
    unfold londonSoftCoulomb londonCoulombKernel
    rw [norm_sub_rev x y]
    exact HS.inv₀ hp.ne'
  refine ⟨HK,?_⟩
  unfold londonSoftNewtonGradient londonNewtonGradient
  exact (HK.pow 3).smul_const _

#print axioms actual_london_soft_newton_derivative
#print axioms actual_london_soft_newton_continuous
#print axioms actual_london_soft_newton_bounds
#print axioms actual_london_soft_newton_limit
end
end LondonLower
