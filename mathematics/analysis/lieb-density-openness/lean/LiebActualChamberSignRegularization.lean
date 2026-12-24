import LiebActualHarrimanWallEnergy

/-! The squared wall quotient of the actual countable filler norm is
integrable with the sum of per-cell budgets. Thus the regularized sign
derivative can be removed by a genuine L² dominated limit. -/
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace LiebFiniteSpinSewing
noncomputable section
set_option maxHeartbeats 2000000

theorem actual_countable_filler_wall_ratio
    {ι X : Type*} [Countable ι] [MeasurableSpace X] (μ : Measure X)
    (D : ι→X→ℝ) (u : X→ℝ) (A : ι→ℝ)
    (hI : ∀ j,Integrable (fun x=>(D j x/u x)^2) μ)
    (hA : ∀ j,(∫ x,(D j x/u x)^2 ∂μ)≤A j)
    (hAsum : Summable A) (hPoint : ∀ᵐ x ∂μ,Summable (fun j=>(D j x)^2)) :
    let M (x : X) := Real.sqrt (∑' j,(D j x)^2)
    Integrable (fun x=>(M x/u x)^2) μ ∧
    (∫ x,(M x/u x)^2 ∂μ)≤∑' j,A j := by
  dsimp only
  let E (j : ι) := ∫ x,(D j x/u x)^2 ∂μ
  have hE (j) : 0≤E j := integral_nonneg fun _=>sq_nonneg _
  have hES : Summable E := hAsum.of_nonneg_of_le hE hA
  have hSummable : ∀ᵐ x ∂μ,Summable (fun j=>(D j x/u x)^2) := by
    filter_upwards [hPoint] with x hx
    have he : (fun j=>(D j x/u x)^2)=fun j=>(D j x)^2*((u x)^2)⁻¹ := by
      funext j
      rw [div_pow,div_eq_mul_inv]
    rw [he]
    exact hx.mul_right _
  have h := actual_countable_square_partial_trace μ (fun j x=>D j x/u x)
    E (∑' j,E j) (tsum_nonneg hE) hI hE (fun _=>rfl) hES rfl hSummable
  have hEq (x : X) :
      (Real.sqrt (∑' j,(D j x/u x)^2))^2=(Real.sqrt (∑' j,(D j x)^2)/u x)^2 := by
    rw [Real.sq_sqrt (tsum_nonneg fun _=>sq_nonneg _),div_pow,
      Real.sq_sqrt (tsum_nonneg fun _=>sq_nonneg _)]
    have he : (fun j=>(D j x/u x)^2)=fun j=>(D j x)^2*((u x)^2)⁻¹ := by
      funext j
      rw [div_pow,div_eq_mul_inv]
    rw [he,tsum_mul_right,div_eq_mul_inv]
  simp_rw [hEq] at h
  refine ⟨h.1,h.2.trans_le ?_⟩
  exact hES.tsum_le_tsum hA hAsum

def literalWallSign (x : ℝ) : ℝ := x/|x|
def regularizedWallSign (ε x : ℝ) : ℝ := x/Real.sqrt (x^2+ε^2)
def regularizedWallSignJet (ε x : ℝ) : ℝ := ε^2/(Real.sqrt (x^2+ε^2))^3

theorem actual_wall_sign_bound (x : ℝ) : |literalWallSign x|≤1 := by
  unfold literalWallSign
  rw [abs_div,abs_abs]
  by_cases h:x=0
  · simp [h]
  · rw [div_self (abs_pos.mpr h).ne']

theorem actual_wall_sign_abs_one {x : ℝ} (hx:x≠0) : |literalWallSign x|=1 := by
  unfold literalWallSign
  rw [abs_div,abs_abs,div_self (abs_pos.mpr hx).ne']

theorem actual_regularized_wall_sign_bound (ε x : ℝ) (hε : 0<ε) :
    |regularizedWallSign ε x|≤1 := by
  unfold regularizedWallSign
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
  rw [one_mul]
  exact (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr (by rw [sq_abs]; nlinarith [sq_nonneg ε])

theorem actual_regularized_wall_sign_derivative (ε x : ℝ) (hε : 0<ε) :
    HasDerivAt (regularizedWallSign ε) (regularizedWallSignJet ε x) x := by
  have hp : 0<x^2+ε^2 := by positivity
  have hq : 0<Real.sqrt (x^2+ε^2) := Real.sqrt_pos.mpr hp
  let q := Real.sqrt (x^2+ε^2)
  have hQ : HasDerivAt (fun y : ℝ=>y^2+ε^2) (2*x) x := by
    convert ((hasDerivAt_id x).pow 2).add_const (ε^2) using 1 <;> simp
  have hS : HasDerivAt (fun y : ℝ=>Real.sqrt (y^2+ε^2)) (2*x/(2*q)) x := hQ.sqrt hp.ne'
  have h : HasDerivAt (regularizedWallSign ε) ((1*q-x*(2*x/(2*q)))/q^2) x :=
    (hasDerivAt_id x).div hS hq.ne'
  have he : (1*q-x*(2*x/(2*q)))/q^2=regularizedWallSignJet ε x := by
    unfold regularizedWallSignJet
    change (1*q-x*(2*x/(2*q)))/q^2=ε^2/q^3
    have hs : q^2=x^2+ε^2 := Real.sq_sqrt hp.le
    field_simp [show q≠0 from hq.ne']
    nlinarith only [hs]
  exact he ▸ h

theorem actual_regularized_wall_jet_weight_bound (ε x : ℝ) (hε : 0<ε) :
    |x*regularizedWallSignJet ε x|≤1 := by
  let q := Real.sqrt (x^2+ε^2)
  have hq : 0<q := Real.sqrt_pos.mpr (by positivity)
  have hq2 : q^2=x^2+ε^2 := Real.sq_sqrt (by positivity)
  have h1 : |x|≤q := (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr (by rw [sq_abs]; nlinarith [sq_nonneg ε])
  have h2 : ε^2≤q^2 := by rw [hq2]; nlinarith [sq_nonneg x]
  have hJ : 0≤regularizedWallSignJet ε x := by
    unfold regularizedWallSignJet
    positivity
  rw [abs_mul,abs_of_nonneg hJ]
  change |x| *(ε^2/q^3)≤1
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0<q^3)).mpr
  have hh := mul_le_mul h1 h2 (sq_nonneg ε) hq.le
  simpa only [one_mul,pow_succ q 2,mul_comm q (q^2)] using hh

theorem actual_regularized_wall_sign_limit (ε : ℕ→ℝ) (hε : Tendsto ε atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n=>regularizedWallSign (ε n) x) atTop (𝓝 (literalWallSign x)) := by
  by_cases hx:x=0
  · subst x; simp [regularizedWallSign,literalWallSign]
  · have hS : Tendsto (fun n=>Real.sqrt (x^2+(ε n)^2)) atTop (𝓝 |x|) := by
      have hQ : Tendsto (fun n=>x^2+(ε n)^2) atTop (𝓝 (x^2)) := by
        simpa only [zero_pow (by norm_num : (2:ℕ)≠0),add_zero] using (tendsto_const_nhds (x:=x^2)).add (hε.pow 2)
      have hh := (Real.continuous_sqrt.tendsto (x^2)).comp hQ
      simpa only [zero_pow (by norm_num : (2:ℕ)≠0),add_zero,Real.sqrt_sq_eq_abs,Function.comp_apply] using hh
    exact (tendsto_const_nhds (x:=x)).div hS (abs_pos.mpr hx).ne'

theorem actual_regularized_wall_sign_jet_limit (ε : ℕ→ℝ) (hε : Tendsto ε atTop (𝓝 0)) (x : ℝ) (hx:x≠0) :
    Tendsto (fun n=>regularizedWallSignJet (ε n) x) atTop (𝓝 0) := by
  have hS : Tendsto (fun n=>Real.sqrt (x^2+(ε n)^2)) atTop (𝓝 |x|) := by
    have hQ : Tendsto (fun n=>x^2+(ε n)^2) atTop (𝓝 (x^2)) := by
      simpa only [zero_pow (by norm_num : (2:ℕ)≠0),add_zero] using (tendsto_const_nhds (x:=x^2)).add (hε.pow 2)
    have hh := (Real.continuous_sqrt.tendsto (x^2)).comp hQ
    simpa only [zero_pow (by norm_num : (2:ℕ)≠0),add_zero,Real.sqrt_sq_eq_abs,Function.comp_apply] using hh
  simpa only [zero_pow (by norm_num : (2:ℕ)≠0),zero_div] using (hε.pow 2).div (hS.pow 3) (pow_ne_zero _ (abs_pos.mpr hx).ne')

#print axioms actual_countable_filler_wall_ratio
#print axioms actual_wall_sign_bound
#print axioms actual_wall_sign_abs_one
#print axioms actual_regularized_wall_sign_bound
#print axioms actual_regularized_wall_sign_derivative
#print axioms actual_regularized_wall_jet_weight_bound
#print axioms actual_regularized_wall_sign_limit
#print axioms actual_regularized_wall_sign_jet_limit
end
end LiebFiniteSpinSewing
