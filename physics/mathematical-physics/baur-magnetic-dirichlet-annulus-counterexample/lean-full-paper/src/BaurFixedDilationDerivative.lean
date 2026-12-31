import BaurFixedRadialVirial
import Mathlib.Analysis.Calculus.ParametricIntegral
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace BaurAnnulus
set_option maxHeartbeats 1200000

theorem baur_fixed_weight_integral_derivative {β : ℝ} (hb : 0<β) (f : ℝ→ℝ)
    (hf : ContinuousOn f (Icc 0 β)) :
    HasDerivAt (fun s : ℝ=>∫ x in (0:ℝ)..β, f x*Real.exp (-s*x))
      (∫ x in (0:ℝ)..β,-(x*f x*Real.exp (-x))) 1 := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 β)
  let F (s x : ℝ) := f x*Real.exp (-s*x)
  let F' (s x : ℝ) := -(x*f x*Real.exp (-s*x))
  have hexp (s : ℝ) : Continuous (fun x : ℝ=>Real.exp (-s*x)) :=
    Real.continuous_exp.comp ((continuous_const : Continuous (fun _ : ℝ=>-s)).mul continuous_id)
  have hcont (s : ℝ) : ContinuousOn (F s) (Icc 0 β) := hf.mul (hexp s).continuousOn
  have hcont' (s : ℝ) : ContinuousOn (F' s) (Icc 0 β) :=
    ((continuous_id.continuousOn.mul hf).mul (hexp s).continuousOn).neg
  have hInt (s : ℝ) : Integrable (F s) μ := by
    have H : IntervalIntegrable (F s) volume 0 β :=
      ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hb.le] using hcont s)
    exact H.1
  have hInt' : Integrable (F' 1) μ := by
    have H : IntervalIntegrable (F' 1) volume 0 β :=
      ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hb.le] using hcont' 1)
    exact H.1
  have hbnd : Integrable (fun x=>|x*f x|) μ := by
    have H : IntervalIntegrable (fun x=>|x*f x|) volume 0 β :=
      ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hb.le] using (continuous_id.continuousOn.mul hf).abs)
    exact H.1
  have hdiff (s x : ℝ) : HasDerivAt (fun s=>F s x) (F' s x) s := by
    have D := (((hasDerivAt_id s).const_mul (-x)).exp).const_mul (f x)
    convert D using 1
    · funext t; unfold F; simp only [id_eq]; congr 2 <;> ring
    · unfold F'; simp; ring
  have hA : ∀ᵐ x ∂μ, x∈Ioc 0 β := ae_restrict_mem measurableSet_Ioc
  have hbound : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball (1:ℝ) (1/2), ‖F' s x‖≤|x*f x| := by
    filter_upwards [hA] with x hx
    intro s hs
    have hs' : 0<s := by
      rw [Metric.mem_ball,Real.dist_eq] at hs
      have H := abs_lt.mp hs
      linarith
    have hE : Real.exp (-s*x)≤1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1.le])
    unfold F'
    rw [Real.norm_eq_abs,abs_neg,abs_mul (x*f x),abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) hE
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F)
    (F':=F') (x₀:=1) (ε:=1/2) (bound:=fun x=>|x*f x|) (by norm_num)
    (Eventually.of_forall fun s=>(hInt s).aestronglyMeasurable)
    (hInt 1) hInt'.aestronglyMeasurable hbound hbnd
    (Eventually.of_forall fun x s _=>hdiff s x)).2
  have E (s : ℝ) : (∫ x in (0:ℝ)..β,f x*Real.exp (-s*x)) = ∫ x,F s x ∂μ := by
    rw [intervalIntegral.integral_of_le hb.le]
  have E' : (∫ x in (0:ℝ)..β,-(x*f x*Real.exp (-x)))=∫ x,F' 1 x ∂μ := by
    rw [intervalIntegral.integral_of_le hb.le]; unfold F' μ; simp only [neg_one_mul]
  simpa only [E,E'] using H

def baurDilationQ (m : ℕ) (β : ℝ) (dv : ℝ→ℝ) (s : ℝ) :=
  s^m*(∫ x in (0:ℝ)..β,x^(m+1)*(dv x)^2*Real.exp (-s*x))
def baurDilationN (m : ℕ) (β : ℝ) (v : ℝ→ℝ) (s : ℝ) :=
  s^(m+1)*(∫ x in (0:ℝ)..β,x^m*(v x)^2*Real.exp (-s*x))
def baurDilationDefect (m : ℕ) (β ν : ℝ) (v dv : ℝ→ℝ) (s : ℝ) :=
  baurDilationQ m β dv s-ν*baurDilationN m β v s

theorem baur_dilation_Q_one (m : ℕ) (β : ℝ) (dv : ℝ→ℝ) :
    baurDilationQ m β dv 1=baurFixedQ m β dv := by
  unfold baurDilationQ baurFixedQ p
  simp only [one_pow,one_mul,neg_mul]
  congr 1
  funext x
  ring

theorem baur_dilation_N_one (m : ℕ) (β : ℝ) (v : ℝ→ℝ) :
    baurDilationN m β v 1=baurFixedN m β v := by
  unfold baurDilationN baurFixedN w
  simp only [one_pow,one_mul,neg_mul]
  congr 1
  funext x
  ring

theorem baur_dilation_Q_derivative (m : ℕ) {β ν : ℝ} (hb : 0<β)
    (E : ActualRegularRadialEigen m β ν) :
    HasDerivAt (baurDilationQ m β E.dv)
      ((m:ℝ)*baurFixedQ m β E.dv-(∫ x in (0:ℝ)..β,x*p m x*(E.dv x)^2)) 1 := by
  have H := baur_fixed_weight_integral_derivative hb (fun x=>x^(m+1)*(E.dv x)^2)
    (((continuous_id.pow _).continuousOn).mul (E.cont_dv.pow 2))
  have P := (hasDerivAt_id (1:ℝ)).pow m
  have T := P.mul H
  convert T using 1
  simp only [Pi.pow_apply,id_eq,one_pow,one_mul,mul_one]
  have E1 : (∫ x in (0:ℝ)..β,x^(m+1)*(E.dv x)^2*Real.exp (-1*x))=baurFixedQ m β E.dv := by
    simpa [baurDilationQ] using baur_dilation_Q_one m β E.dv
  have E2 : (∫ x in (0:ℝ)..β,-(x*(x^(m+1)*(E.dv x)^2)*Real.exp (-x)))=
      -(∫ x in (0:ℝ)..β,x*p m x*(E.dv x)^2) := by
    rw [← intervalIntegral.integral_neg];congr 1;funext x;unfold p;ring
  rw [E1,E2]
  ring

theorem baur_dilation_N_derivative (m : ℕ) {β ν : ℝ} (hb : 0<β)
    (E : ActualRegularRadialEigen m β ν) :
    HasDerivAt (baurDilationN m β E.v)
      (((m:ℝ)+1)*baurFixedN m β E.v-(∫ x in (0:ℝ)..β,x*w m x*(E.v x)^2)) 1 := by
  have H := baur_fixed_weight_integral_derivative hb (fun x=>x^m*(E.v x)^2)
    (((continuous_id.pow _).continuousOn).mul (E.cont_v.pow 2))
  have P := (hasDerivAt_id (1:ℝ)).pow (m+1)
  have T := P.mul H
  convert T using 1
  simp only [Pi.pow_apply,id_eq,one_pow,one_mul,mul_one,Nat.cast_add,Nat.cast_one]
  have E1 : (∫ x in (0:ℝ)..β,x^m*(E.v x)^2*Real.exp (-1*x))=baurFixedN m β E.v := by
    simpa [baurDilationN] using baur_dilation_N_one m β E.v
  have E2 : (∫ x in (0:ℝ)..β,-(x*(x^m*(E.v x)^2)*Real.exp (-x)))=
      -(∫ x in (0:ℝ)..β,x*w m x*(E.v x)^2) := by
    rw [← intervalIntegral.integral_neg];congr 1;funext x;unfold w;ring
  rw [E1,E2]
  ring

theorem baur_fixed_dilation_defect_negative_derivative (m : ℕ) {β ν : ℝ} (hb : 0<β)
    (E : ActualPositiveRadialEigen m β ν) :
    ∃ δ : ℝ, 0<δ ∧ HasDerivAt (baurDilationDefect m β ν E.v E.dv) (-δ) 1 ∧
      baurDilationDefect m β ν E.v E.dv 1=0 := by
  have hQ := baur_fixed_radial_energy_eq m hb E.toActualRegularRadialEigen
  have hW := baur_fixed_radial_weighted_identity m hb E.toActualRegularRadialEigen
  have hC := baur_fixed_cross_negative m hb E
  have hN : 0≤baurFixedN m β E.v := by
    unfold baurFixedN
    apply intervalIntegral.integral_nonneg hb.le
    intro x hx
    exact mul_nonneg (actual_radial_weight_nonneg m x hx.1) (sq_nonneg _)
  let δ := ν*baurFixedN m β E.v-baurFixedCross m β E.v E.dv
  refine ⟨δ,by dsimp [δ]; nlinarith [mul_nonneg E.nu_pos.le hN],?_,?_⟩
  · have Hd := (baur_dilation_Q_derivative m hb E.toActualRegularRadialEigen).sub
      ((baur_dilation_N_derivative m hb E.toActualRegularRadialEigen).const_mul ν)
    convert Hd using 1
    dsimp [δ]
    rw [hQ]
    linarith [hW]
  · unfold baurDilationDefect
    rw [baur_dilation_Q_one,baur_dilation_N_one,hQ,sub_self]

#print axioms baur_fixed_weight_integral_derivative
#print axioms baur_dilation_Q_derivative
#print axioms baur_dilation_N_derivative
#print axioms baur_fixed_dilation_defect_negative_derivative
end BaurAnnulus
