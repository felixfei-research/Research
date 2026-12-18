import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open scoped ENNReal NNReal
open Finset Filter Topology
noncomputable section
namespace GWNoAC
set_option maxHeartbeats 800000

theorem near_critical_poisson_parameter (c s : ℝ) (hc : 1<c) (hc2 : c≤2)
    (hs : 0<s) (hs1 : s≤1) (fixed : s=1-Real.exp (-(c*s))) :
    c*s≤16*(c-1) := by
  let x := c*s
  have hc0 : 0<c := by linarith
  have hx : 0<x := mul_pos hc0 hs
  have hx2 : x≤2 := (mul_le_of_le_one_right hc0.le hs1).trans hc2
  let a := 1-Real.exp (-x/2)
  have ha : 0≤a := by
    dsimp [a]
    rw [sub_nonneg,←Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have haU : a≤x/2 := by
    dsimp [a]
    linarith [Real.add_one_le_exp (-x/2)]
  have haL : x/(2+x)≤a := by
    have hh := Real.add_one_le_exp (x/2)
    have e0 : 0<Real.exp (x/2) := Real.exp_pos _
    have h0 : 0<2+x := by linarith
    dsimp [a]
    rw [show -x/2=-(x/2) by ring,Real.exp_neg]
    rw [div_le_iff₀ h0]
    have hg := mul_le_mul_of_nonneg_right hh (show 0≤(Real.exp (x/2))⁻¹ by positivity)
    rw [show (x/2+1)*((Real.exp (x/2))⁻¹) = x/2*((Real.exp (x/2))⁻¹)+(Real.exp (x/2))⁻¹ by ring,
      mul_inv_cancel₀ e0.ne'] at hg
    nlinarith
  have hsEq : s=2*a-a^2 := by
    change s=1-Real.exp (-x) at fixed
    rw [fixed,show -x=(-x/2)+(-x/2) by ring,Real.exp_add]
    dsimp [a]
    ring
  have hx4 : x/4≤a := (div_le_div_of_nonneg_left hx.le (by positivity) (by linarith)).trans haL
  have hsq : (x/4)^2≤a^2 := pow_le_pow_left₀ (by positivity) hx4 2
  have hDiff : x^2/16≤x-s := by nlinarith
  have hMul : x*(c-1)=c*(x-s) := by dsimp [x]; ring
  have hle : x-s≤x*(c-1) := by
    rw [hMul]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc.le) (show 0≤x-s by nlinarith [sq_nonneg x])]
  have hxge : x*x≤(16*(c-1))*x := by nlinarith
  exact le_of_mul_le_mul_right hxge hx

/-- Poisson weights conditioned on at least one infinite child. -/
def conditionedWeight (x : ℝ) (j : ℕ) : ℝ≥0∞ :=
  if j=0 then 0 else ENNReal.ofReal (x^j/((j.factorial:ℝ)*(Real.exp x-1)))

theorem conditionedWeight_nonzero_derivative (x : ℝ) (hx : 0<x) :
    (conditionedWeight x 2)>0 := by
  unfold conditionedWeight
  rw [if_neg (by decide : (2:ℕ)≠0)]
  apply ENNReal.ofReal_pos.mpr
  have hE : 0<Real.exp x-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  exact div_pos (pow_pos hx _) (mul_pos (by positivity) hE)

def poissonGrowthConstant (q : ℝ) : ℝ :=
  (⌈q⌉₊.factorial:ℝ)*Real.exp (Real.exp 1)

theorem conditioned_poisson_multichild_small (x : ℝ) (hx : 0<x) (hx1 : x≤1)
    (B : ℕ→ℝ≥0∞) (C q : ℝ) (hC : 0≤C) (hq : 0≤q)
    (hB : ∀ j≥2, B j≤ENNReal.ofReal (C*(j:ℝ)^q)) :
    (∑' k : ℕ,conditionedWeight x (k+2)*B (k+2))≤
      ENNReal.ofReal (C * poissonGrowthConstant q * x) := by
  let m := ⌈q⌉₊
  have hm : q≤(m:ℝ) := Nat.le_ceil _
  have hE : 0<Real.exp x-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hCoeff (k : ℕ) : conditionedWeight x (k+2)*B (k+2) ≤
      ENNReal.ofReal (C*x*(m.factorial:ℝ)) *
        ENNReal.ofReal ((Real.exp 1)^(k+2)/((k+2).factorial:ℝ)) := by
    let j := k+2
    have hj : 2≤j := by dsimp [j]; omega
    have hj0 : 0<j := by omega
    have hj1 : (1:ℝ)≤j := by exact_mod_cast (show 1≤j by omega)
    have hfac : 0<((j.factorial:ℕ):ℝ) := by positivity
    have hPower : x^j≤x^2 := pow_le_pow_of_le_one hx.le hx1 hj
    have hexp : x≤Real.exp x-1 := by linarith [Real.add_one_le_exp x]
    have hpRat : x^j/((j.factorial:ℝ)*(Real.exp x-1))≤x/(j.factorial:ℝ) := by
      rw [div_mul_eq_div_div,div_right_comm]
      apply div_le_div_of_nonneg_right _ hfac.le
      exact (div_le_iff₀ hE).mpr (hPower.trans (by nlinarith [mul_le_mul_of_nonneg_left hexp hx.le]))
    have hPow : (j:ℝ)^q ≤ (m.factorial:ℝ)*(Real.exp 1)^j := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hj1 hm
      rw [Real.rpow_natCast] at h1
      refine h1.trans ?_
      have hh := Real.pow_div_factorial_le_exp (x:=(j:ℝ)) (show 0≤(j:ℝ) by positivity) m
      rw [←Real.exp_nat_mul,mul_one] 
      exact (div_le_iff₀ (by positivity)).mp hh |>.trans_eq (by ring)
    unfold conditionedWeight
    rw [if_neg (by omega : k+2≠0)]
    apply (mul_le_mul' (ENNReal.ofReal_le_ofReal hpRat) (hB _ hj)).trans
    rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_left hPow (show 0≤x*C/(j.factorial:ℝ) by positivity)
    convert hh using 1 <;> ring
  apply (ENNReal.tsum_le_tsum hCoeff).trans
  rw [ENNReal.tsum_mul_left]
  have hFull : (∑' j : ℕ,ENNReal.ofReal ((Real.exp 1)^j / (j.factorial:ℝ))) =
      ENNReal.ofReal (Real.exp (Real.exp 1)) := by
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun j=>by positivity) (Real.summable_pow_div_factorial _)]
    congr 1
    nth_rw 2 [Real.exp_eq_exp_ℝ]
    exact (congr_fun (NormedSpace.exp_eq_tsum_div (𝕂:=ℝ) (𝔸:=ℝ)) _).symm
  have ht := ENNReal.tsum_comp_le_tsum_of_injective (f:=fun j : ℕ=>j+2)
    (by intro a b h; change a+2=b+2 at h; omega) (fun j : ℕ=>ENNReal.ofReal ((Real.exp 1)^j/(j.factorial:ℝ)))
  rw [hFull] at ht
  refine (mul_le_mul_left' ht _).trans_eq ?_
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp [poissonGrowthConstant,m]
  ring

theorem conditioned_poisson_sum_one (x : ℝ) (hx : 0<x) :
    ∑' j : ℕ,conditionedWeight x j = 1 := by
  have hE : 0<Real.exp x-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  let f : ℕ→ℝ := fun j=>x^j/(j.factorial:ℝ)
  have hf : Summable f := Real.summable_pow_div_factorial x
  have hs : ∑' j : ℕ,f j=Real.exp x := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  have hTail : ∑' j : ℕ,f (j+1)=Real.exp x-1 := by
    have hh := hf.sum_add_tsum_nat_add 1
    rw [hs,Finset.sum_range_one] at hh
    have h1 : f 0=1 := by simp [f]
    rw [h1] at hh
    linarith
  have he (j : ℕ) : conditionedWeight x (j+1)=
    ENNReal.ofReal ((Real.exp x-1)⁻¹)*ENNReal.ofReal (f (j+1)) := by
    rw [conditionedWeight,if_neg (by omega),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [f]
    rw [div_mul_eq_div_div]
    ring
  have hZero : conditionedWeight x 0=0 := by simp [conditionedWeight]
  have hAdj : (∑' j : ℕ,conditionedWeight x j)=∑' j : ℕ,conditionedWeight x (j+1) := by
    rw [tsum_eq_zero_add' (f:=conditionedWeight x) ENNReal.summable,hZero,zero_add]
  calc
    _ = ∑' j : ℕ,conditionedWeight x (j+1) := hAdj
    _ = ∑' j : ℕ,ENNReal.ofReal ((Real.exp x-1)⁻¹)*ENNReal.ofReal (f (j+1)) := tsum_congr he
    _ = ENNReal.ofReal ((Real.exp x-1)⁻¹)*ENNReal.ofReal (Real.exp x-1) := by
      rw [ENNReal.tsum_mul_left]
      have hh := ENNReal.ofReal_tsum_of_nonneg (f:=fun j=>f (j+1)) (fun j=>by dsimp [f]; positivity)
        ((summable_nat_add_iff 1).mpr hf)
      rw [hTail] at hh
      rw [←hh]
    _ = 1 := by
      rw [←ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hE.ne',ENNReal.ofReal_one]

/-- The fixed-point mass of real boundary values is zero or one, because the
conditioned Poisson law has a genuine two-child branch. -/
theorem real_boundary_mass_zero_one (x : ℝ) (hx : 0<x) (θ : ℝ≥0∞) (hθ : θ≤1)
    (hFixed : θ=∑' j : ℕ,conditionedWeight x j*θ^j) :
    θ=0 ∨ θ=1 := by
  by_contra! hh
  have hpos : 0<θ := pos_iff_ne_zero.mpr hh.1
  have hlt : θ<1 := lt_of_le_of_ne hθ hh.2
  have hpt (j : ℕ) : conditionedWeight x j*θ^j≤conditionedWeight x j*θ := by
    by_cases hj : j=0
    · subst j; simp [conditionedWeight]
    · have hh : θ^j ≤ θ^1 := pow_le_pow_of_le_one (zero_le _) hθ (show 1≤j by omega)
      exact mul_le_mul_left' (by simpa only [pow_one] using hh) _
  have hstrict : conditionedWeight x 2*θ^2 < conditionedWeight x 2*θ := by
    apply (ENNReal.mul_lt_mul_left (conditionedWeight_nonzero_derivative x hx).ne'
      (by simp [conditionedWeight] : conditionedWeight x 2≠⊤)).mpr
    rw [pow_two]
    simpa using (ENNReal.mul_lt_mul_left hpos.ne' (hlt.trans ENNReal.one_lt_top).ne).mpr hlt
  have hm : (∑' j : ℕ,conditionedWeight x j*θ)=θ := by rw [ENNReal.tsum_mul_right,conditioned_poisson_sum_one x hx,one_mul]
  have hfin : (∑' j : ℕ,conditionedWeight x j*θ)≠⊤ := by rw [hm]; exact (hlt.trans ENNReal.one_lt_top).ne
  have hLt := ENNReal.tsum_lt_tsum (f:=fun j : ℕ=>conditionedWeight x j*θ^j)
    (g:=fun j : ℕ=>conditionedWeight x j*θ) (i:=2)
      (by rw [←hFixed]; exact (hlt.trans ENNReal.one_lt_top).ne) hpt hstrict
  rw [hm,←hFixed] at hLt
  exact lt_irrefl _ hLt

#print axioms conditioned_poisson_sum_one
#print axioms real_boundary_mass_zero_one
#print axioms near_critical_poisson_parameter
#print axioms conditioned_poisson_multichild_small
end GWNoAC
