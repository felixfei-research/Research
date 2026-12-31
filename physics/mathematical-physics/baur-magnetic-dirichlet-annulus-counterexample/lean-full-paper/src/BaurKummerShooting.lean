import BaurKummerODE
import Mathlib.Analysis.Calculus.Deriv.MeanValue
noncomputable section
open Real Set Filter
open scoped Topology
namespace BaurAnnulus
set_option maxHeartbeats 800000

theorem baur_kummer_at_origin (m : ℕ) (ν : ℝ) : baurKummer m ν 0=1 := by
  unfold baurKummer baurSeries
  rw [tsum_eq_single 0]
  · norm_num [baurKummerCoeff]
  · intro k hk
    rw [zero_pow hk, mul_zero]

theorem baur_kummer_parameter_zero (m : ℕ) (x : ℝ) : baurKummer m 0 x=1 := by
  unfold baurKummer baurSeries
  rw [tsum_eq_single 0]
  · norm_num [baurKummerCoeff]
  · intro k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [baur_kummer_coeff_zero_parameter,zero_mul]

theorem baur_kummer_parameter_one (m : ℕ) (x : ℝ) :
    baurKummer m 1 x=1-x/((m:ℝ)+1) := by
  unfold baurKummer baurSeries
  have hS := baur_series_summable (fun k=>baur_kummer_coeff_abs_bound m k (by norm_num : (0:ℝ)≤1) le_rfl) x
  rw [← hS.sum_add_tsum_nat_add 2]
  have H : (fun k : ℕ=>baurKummerCoeff m 1 (k+2)*x^(k+2))=0 := by
    funext k
    rw [baur_kummer_coeff_one_parameter_tail,zero_mul,Pi.zero_apply]
  rw [H]
  change (∑ i ∈ Finset.range 2,baurKummerCoeff m 1 i*x^i)+(∑' k : ℕ,(0:ℝ)) = _
  rw [tsum_zero,add_zero]
  simp [Finset.sum_range_succ,baurKummerCoeff]
  ring

theorem baur_kummer_parameter_continuousOn (m : ℕ) (x : ℝ) :
    ContinuousOn (fun ν=>baurKummer m ν x) (Icc 0 1) := by
  apply continuousOn_tsum (u:=fun k : ℕ=>|x|^k/(Nat.factorial k:ℝ))
  · intro k
    exact ((baur_kummer_coeff_continuous m k).mul continuous_const).continuousOn
  · exact Real.summable_pow_div_factorial |x|
  · intro k ν hν
    exact baur_series_term_bound (fun i=>baur_kummer_coeff_abs_bound m i hν.1 hν.2) (abs_nonneg _) le_rfl k

theorem baur_kummer_Dx_neg (m : ℕ) {ν : ℝ} (hν0 : 0<ν) (hν1 : ν≤1) {x : ℝ} (hx : 0≤x) :
    baurKummerDx m ν x<0 := by
  unfold baurKummerDx baurSeries
  have H := baur_series_summable (baur_factorial_bound_diff (fun k=>baur_kummer_coeff_abs_bound m k hν0.le hν1)) x
  rw [H.tsum_eq_zero_add]
  have H0 : baurSeriesDiff (baurKummerCoeff m ν) 0*x^0<0 := by
    unfold baurSeriesDiff
    simp [baur_kummer_coeff_one]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hν0) (by positivity)
  have Htail : (∑' k : ℕ,baurSeriesDiff (baurKummerCoeff m ν) (k+1)*x^(k+1))≤0 := by
    apply tsum_nonpos
    intro k
    unfold baurSeriesDiff
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (baur_kummer_coeff_nonpos m (k+1) hν0.le hν1))
      (by positivity)
  linarith

theorem baur_kummer_strictAntiOn (m : ℕ) {ν : ℝ} (hν0 : 0<ν) (hν1 : ν≤1) :
    StrictAntiOn (baurKummer m ν) (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
  · exact ((baur_kummer_contDiff_two m hν0.le hν1).continuous).continuousOn
  · intro x hx
    rw [(baur_kummer_hasDerivAt m hν0.le hν1 x).deriv]
    exact baur_kummer_Dx_neg m hν0 hν1 (interior_subset hx)

theorem baur_kummer_first_positive_root (m : ℕ) {β : ℝ} (hβ : (m:ℝ)+1≤β) :
    ∃ ν : ℝ, 0<ν ∧ ν≤1 ∧ baurKummer m ν β=0 ∧
      ∀ x∈Ioo 0 β, 0<baurKummer m ν x := by
  have H := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num)
    (baur_kummer_parameter_continuousOn m β)
  -- Reverse the endpoint order by applying the intermediate value theorem to the negative function.
  have H' := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num)
    (baur_kummer_parameter_continuousOn m β).neg
  have hb : 0≤-(baurKummer m 1 β) := by
    rw [baur_kummer_parameter_one]
    have hp : 0<(m:ℝ)+1 := by positivity
    have T := (le_div_iff₀ hp).mpr (by simpa using hβ : 1*((m:ℝ)+1)≤β)
    linarith
  have h0 : -(baurKummer m 0 β)≤0 := by rw [baur_kummer_parameter_zero]; norm_num
  obtain ⟨ν,hν,hE⟩ := H' (show (0:ℝ)∈Icc (-(baurKummer m 0 β)) (-(baurKummer m 1 β)) from ⟨h0,hb⟩)
  have hEq : baurKummer m ν β=0 := by change -(baurKummer m ν β)=0 at hE; linarith
  have hp : 0<ν := by
    by_contra! h
    have e : ν=0 := le_antisymm h hν.1
    rw [e,baur_kummer_parameter_zero] at hEq
    norm_num at hEq
  refine ⟨ν,hp,hν.2,hEq,?_⟩
  intro x hx
  have H := baur_kummer_strictAntiOn m hp hν.2 hx.1.le (show β∈Ici 0 from by change 0≤β; linarith [show (0:ℝ)≤m by positivity]) hx.2
  linarith

#print axioms baur_kummer_at_origin
#print axioms baur_kummer_parameter_zero
#print axioms baur_kummer_parameter_one
#print axioms baur_kummer_parameter_continuousOn
#print axioms baur_kummer_Dx_neg
#print axioms baur_kummer_first_positive_root
end BaurAnnulus
