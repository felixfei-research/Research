import BaurKummerPowerSeries
noncomputable section
open Real Set Filter
open scoped Topology
namespace BaurAnnulus
set_option maxHeartbeats 800000

theorem baur_series_diff_weighted_summable {c : ℕ→ℝ} (hc : BaurFactorialBound c) (x : ℝ) :
    Summable (fun k : ℕ => (k:ℝ)*c k*x^k) := by
  apply (summable_nat_add_iff 1).mp
  have H := (baur_series_summable (baur_factorial_bound_diff hc) x).mul_left x
  convert H using 1
  funext k
  simp [baurSeriesDiff,pow_succ]
  ring

theorem baur_series_diff_weighted {c : ℕ→ℝ} (hc : BaurFactorialBound c) (x : ℝ) :
    x*baurSeries (baurSeriesDiff c) x =
      ∑' k : ℕ,(k:ℝ)*c k*x^k := by
  rw [(baur_series_diff_weighted_summable hc x).tsum_eq_zero_add]
  simp only [Nat.cast_zero,zero_mul,pow_zero,zero_add]
  unfold baurSeries
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  simp [baurSeriesDiff,pow_succ]
  ring

theorem baur_series_contDiff_one {c : ℕ→ℝ} (hc : BaurFactorialBound c) :
    ContDiff ℝ 1 (baurSeries c) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x=>(baur_series_hasDerivAt hc x).differentiableAt,?_⟩
  have E : deriv (baurSeries c) = baurSeries (baurSeriesDiff c) := by
    funext x
    exact (baur_series_hasDerivAt hc x).deriv
  rw [E]
  exact baur_series_continuous (baur_factorial_bound_diff hc)

theorem baur_series_contDiff_two {c : ℕ→ℝ} (hc : BaurFactorialBound c) :
    ContDiff ℝ 2 (baurSeries c) := by
  rw [show (2:WithTop ℕ∞)=1+1 by norm_num,contDiff_succ_iff_deriv]
  refine ⟨fun x=>(baur_series_hasDerivAt hc x).differentiableAt,by simp,?_⟩
  have E : deriv (baurSeries c) = baurSeries (baurSeriesDiff c) := by
    funext x
    exact (baur_series_hasDerivAt hc x).deriv
  rw [E]
  exact baur_series_contDiff_one (baur_factorial_bound_diff hc)

def baurKummer (m : ℕ) (ν x : ℝ) : ℝ := baurSeries (baurKummerCoeff m ν) x
def baurKummerDx (m : ℕ) (ν x : ℝ) : ℝ := baurSeries (baurSeriesDiff (baurKummerCoeff m ν)) x
def baurKummerDxx (m : ℕ) (ν x : ℝ) : ℝ := baurSeries (baurSeriesDiff (baurSeriesDiff (baurKummerCoeff m ν))) x

theorem baur_kummer_hasDerivAt (m : ℕ) {ν : ℝ} (h0 : 0≤ν) (h1 : ν≤1) (x : ℝ) :
    HasDerivAt (baurKummer m ν) (baurKummerDx m ν x) x :=
  baur_series_hasDerivAt (fun k=>baur_kummer_coeff_abs_bound m k h0 h1) x

theorem baur_kummer_Dx_hasDerivAt (m : ℕ) {ν : ℝ} (h0 : 0≤ν) (h1 : ν≤1) (x : ℝ) :
    HasDerivAt (baurKummerDx m ν) (baurKummerDxx m ν x) x :=
  baur_series_hasDerivAt (baur_factorial_bound_diff (fun k=>baur_kummer_coeff_abs_bound m k h0 h1)) x

theorem baur_kummer_contDiff_two (m : ℕ) {ν : ℝ} (h0 : 0≤ν) (h1 : ν≤1) :
    ContDiff ℝ 2 (baurKummer m ν) :=
  baur_series_contDiff_two (fun k=>baur_kummer_coeff_abs_bound m k h0 h1)

theorem baur_kummer_ODE (m : ℕ) {ν : ℝ} (h0 : 0≤ν) (h1 : ν≤1) (x : ℝ) :
    x*baurKummerDxx m ν x+((m:ℝ)+1-x)*baurKummerDx m ν x+ν*baurKummer m ν x=0 := by
  let c:=baurKummerCoeff m ν
  let d:=baurSeriesDiff c
  have hc : BaurFactorialBound c := fun k=>baur_kummer_coeff_abs_bound m k h0 h1
  have hd := baur_factorial_bound_diff hc
  have Hc := baur_series_summable hc x
  have Hd := baur_series_summable hd x
  have Hwc := baur_series_diff_weighted_summable hc x
  have Hwd := baur_series_diff_weighted_summable hd x
  change x*baurSeries (baurSeriesDiff d) x+((m:ℝ)+1-x)*baurSeries d x+ν*baurSeries c x=0
  have E : x*baurSeries (baurSeriesDiff d) x + ((m:ℝ)+1)*baurSeries d x +
      ν*baurSeries c x - x*baurSeries (baurSeriesDiff c) x=0 := by
    rw [baur_series_diff_weighted hd,baur_series_diff_weighted hc]
    unfold baurSeries
    rw [← Hd.tsum_mul_left ((m:ℝ)+1),← Hc.tsum_mul_left ν]
    rw [← Hwd.tsum_add (Hd.mul_left _),← (Hwd.add (Hd.mul_left _)).tsum_add (Hc.mul_left _),← Summable.tsum_sub ((Hwd.add (Hd.mul_left _)).add (Hc.mul_left _)) Hwc]
    have HH(k : ℕ) : (k:ℝ)*d k*x^k+((m:ℝ)+1)*(d k*x^k)+ν*(c k*x^k)-(k:ℝ)*c k*x^k=0 := by
      have H:=baur_kummer_coefficient_recurrence m k ν
      change ((k:ℝ)+1)*((m:ℝ)+(k:ℝ)+1)*c (k+1)=_ at H
      unfold d baurSeriesDiff
      calc
        _ = (((k:ℝ)+1)*((m:ℝ)+(k:ℝ)+1)*c (k+1)-((k:ℝ)-ν)*c k)*x^k := by ring
        _ = 0 := by rw [H]; ring
    change (∑' k : ℕ,((k:ℝ)*d k*x^k+((m:ℝ)+1)*(d k*x^k)+ν*(c k*x^k)-(k:ℝ)*c k*x^k))=0
    simp_rw [HH]
    simp
  change x*baurSeries (baurSeriesDiff d) x+((m:ℝ)+1-x)*baurSeries d x+ν*baurSeries c x=0
  linarith

#print axioms baur_series_diff_weighted
#print axioms baur_kummer_hasDerivAt
#print axioms baur_kummer_Dx_hasDerivAt
#print axioms baur_kummer_contDiff_two
#print axioms baur_kummer_ODE
end BaurAnnulus
