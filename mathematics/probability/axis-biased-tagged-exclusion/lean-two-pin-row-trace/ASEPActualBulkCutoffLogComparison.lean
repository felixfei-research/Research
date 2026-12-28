import ASEPActualBulkPhysicalFiberLog
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 800000

theorem actualBulkCutoffLogComparison (γ c C r:ℝ) (hγ:0<γ) (hc:0<c) (hC:0<C) (hr:0<r) (n:ℕ):
    Real.log (2+((n+1:ℕ):ℝ)/r)≤(Real.log 3+1/γ+c+|Real.log C|+1)*
      actualCutoffDegreeScale γ (Real.log (C/r)/c) n:=by
  let x:ℝ:=(n:ℝ)+1
  let b:=actualCutoffDegreeScale γ (Real.log (C/r)/c) n
  have hx:1≤x:=by unfold x;linarith [show 0≤(n:ℝ) by positivity]
  have hx0:0<x:=by linarith
  have hb1:1≤b:=(Real.one_le_rpow hx hγ.le).trans (le_max_left _ _)
  have hb:0<b:=by linarith
  have hlogx:Real.log x≤b/γ:=by
    have h:=Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 γ)
    rw [Real.log_rpow hx0] at h
    have hbpow:x^γ≤b:=le_max_left _ _
    apply (le_div_iff₀ hγ).2
    linarith
  have hlog3:0≤Real.log 3:=Real.log_nonneg (by norm_num)
  have hL:Real.log (C/r)/c≤b:=le_max_right _ _
  have hlogR:Real.log (1/r)≤c*b+|Real.log C|:=by
    rw [Real.log_div (by norm_num) hr.ne',Real.log_one,zero_sub]
    rw [Real.log_div hC.ne' hr.ne'] at hL
    have hh:Real.log C-Real.log r≤c*b:=by simpa [mul_comm] using (div_le_iff₀ hc).1 hL
    linarith [neg_abs_le (Real.log C)]
  have hlogbig:Real.log (3*x)≤(Real.log 3+1/γ)*b:=by
    rw [Real.log_mul (by norm_num:(3:ℝ)≠0) hx0.ne']
    have ha:Real.log 3≤Real.log 3*b:=by nlinarith
    have hb':b/γ=(1/γ)*b:=by ring
    rw [hb'] at hlogx
    nlinarith
  rw [Nat.cast_add,Nat.cast_one]
  change Real.log (2+x/r)≤_
  by_cases hr1:1≤r
  · have hratio:x/r≤x:=(div_le_iff₀ hr).2 (by nlinarith)
    have hp:2+x/r≤3*x:=by linarith
    have hlog:=Real.log_le_log (by positivity:0<2+x/r) hp
    apply hlog.trans
    apply hlogbig.trans
    have hh:0≤(c+|Real.log C|+1)*b:=by positivity
    nlinarith
  · have hrlt:r<1:=lt_of_not_ge hr1
    have hh:2≤2/r:=(le_div_iff₀ hr).2 (by linarith)
    have hp:2+x/r≤3*x*(1/r):=by
      have hp':2+x≤3*x:=by linarith
      have hpp:=div_le_div_of_nonneg_right hp' hr.le
      calc
        _≤2/r+x/r:=add_le_add_right hh _
        _=(2+x)/r:=by unfold x;ring
        _≤(3*x)/r:=hpp
        _=_:=by ring
    have hlog:=Real.log_le_log (by positivity:0<2+x/r) hp
    rw [Real.log_mul (by positivity:3*x≠0) (by positivity:1/r≠0)] at hlog
    apply hlog.trans
    have hc':|Real.log C|≤|Real.log C| * b:=by nlinarith [abs_nonneg (Real.log C)]
    nlinarith

#print axioms actualBulkCutoffLogComparison
end
end ASEPTwoPin
