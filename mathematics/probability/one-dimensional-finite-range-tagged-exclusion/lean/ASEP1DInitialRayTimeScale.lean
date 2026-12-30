import ASEP1DInitialRayBlockGaussian
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
def initialRayClock (a:ℝ) (t:NNReal):ℕ:=(⌊a*(t:ℝ)⌋:ℤ).natAbs
theorem initialRayClock_mono (a:ℝ):Monotone (initialRayClock a):=by
  intro s t hst
  have hst':(s:ℝ)≤t:=NNReal.coe_le_coe.mpr hst
  unfold initialRayClock
  by_cases ha:0≤a
  · have H:=Int.floor_mono (mul_le_mul_of_nonneg_left hst' ha)
    have hs:0≤⌊a*(s:ℝ)⌋:=Int.floor_nonneg.mpr (mul_nonneg ha (NNReal.coe_nonneg _))
    have ht:0≤⌊a*(t:ℝ)⌋:=Int.floor_nonneg.mpr (mul_nonneg ha (NNReal.coe_nonneg _))
    omega
  · have ha':a≤0:=le_of_not_ge ha
    have H:=Int.floor_mono (mul_le_mul_of_nonpos_left hst' ha')
    have hs:⌊a*(s:ℝ)⌋≤0:=by have J:=Int.floor_le_floor (show a*(s:ℝ)≤0 from mul_nonpos_of_nonpos_of_nonneg ha' (NNReal.coe_nonneg _));simpa using J
    have ht:⌊a*(t:ℝ)⌋≤0:=by have J:=Int.floor_le_floor (show a*(t:ℝ)≤0 from mul_nonpos_of_nonpos_of_nonneg ha' (NNReal.coe_nonneg _));simpa using J
    omega
theorem initialRayClock_error (a:ℝ) (t:NNReal):
    |(initialRayClock a t:ℝ)-|a| *(t:ℝ)|≤1:=by
  have h1:=Int.floor_le (a*(t:ℝ))
  have h2:=Int.lt_floor_add_one (a*(t:ℝ))
  have h3:|((⌊a*(t:ℝ)⌋:ℤ):ℝ)-a*t|≤1:=by rw [abs_le];constructor <;> linarith
  have H:=abs_abs_sub_abs_le_abs_sub ((⌊a*(t:ℝ)⌋:ℤ):ℝ) (a*(t:ℝ))
  have hN:(initialRayClock a t:ℝ)=|((⌊a*(t:ℝ)⌋:ℤ):ℝ)|:=by unfold initialRayClock;rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [hN]
  rw [abs_mul,abs_of_nonneg (NNReal.coe_nonneg t)] at H
  exact H.trans h3
theorem initialRayClock_scaledLimit (a:ℝ) (t:NNReal):
    Tendsto (fun n:ℕ=>(initialRayClock a (((n^2:ℕ):NNReal)*t):ℝ)/(n:ℝ)^2) atTop (𝓝 (|a| *(t:ℝ))):=by
  have hnat:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hInv:Tendsto (fun n:ℕ=>((n:ℝ)⁻¹)^2) atTop (𝓝 0):=by simpa using (tendsto_inv_atTop_zero.comp hnat).pow 2
  have hErr:Tendsto (fun n:ℕ=>|(initialRayClock a (((n^2:ℕ):NNReal)*t):ℝ)/(n:ℝ)^2-|a| *(t:ℝ)|) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hInv
    · exact Filter.Eventually.of_forall fun _=>abs_nonneg _
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      have hn0:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
      have H:=initialRayClock_error a (((n^2:ℕ):NNReal)*t)
      push_cast at H
      have J:=div_le_div_of_nonneg_right H (sq_nonneg (n:ℝ))
      have D:((n:ℝ)^2)≠0:=pow_ne_zero _ hn0.ne'
      have hEq: ((initialRayClock a (((n^2:ℕ):NNReal)*t):ℝ)/(n:ℝ)^2-|a| *(t:ℝ))=
        ((initialRayClock a (((n:NNReal)^2)*t):ℝ)-|a| *((n:ℝ)^2*(t:ℝ)))/(n:ℝ)^2:=by
        push_cast
        field_simp [D]
      rw [hEq,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ)),inv_pow,←one_div]
      exact J
  exact (tendsto_iff_dist_tendsto_zero).mpr (by simpa [Real.dist_eq] using hErr)
#print axioms initialRayClock_mono
#print axioms initialRayClock_error
#print axioms initialRayClock_scaledLimit
end
end ASEP1D
