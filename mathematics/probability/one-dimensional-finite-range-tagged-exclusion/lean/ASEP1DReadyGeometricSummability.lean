import ASEP1DReadyStratumHolder
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem polynomialGeometric_summable (q:ℝ) (hq:0<q) (hq1:q<1) (k:ℕ):
    Summable (fun n:ℕ=>((n:ℝ)+1)^k*q^n):=by
  apply summable_of_ratio_test_tendsto_lt_one hq1
  · exact Eventually.of_forall fun n=>by positivity
  have hInv:Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hBase:Tendsto (fun n:ℕ=>1+((n:ℝ)+1)⁻¹) atTop (𝓝 1):=by simpa using tendsto_const_nhds.add hInv
  have H:Tendsto (fun n:ℕ=>(1+((n:ℝ)+1)⁻¹)^k*q) atTop (𝓝 q):=by simpa using (hBase.pow k).mul_const q
  convert H using 1
  funext n
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),abs_of_pos (by positivity),Nat.cast_add,Nat.cast_one,pow_succ q]
  have e:((n:ℝ)+1+1)^k=(((n:ℝ)+1)*(1+((n:ℝ)+1)⁻¹))^k:=by
    congr 1
    field_simp
  rw [e,mul_pow]
  field_simp
theorem polynomialGeometric_tsum_ne_top (q:ℝ) (hq:0<q) (hq1:q<1) (D:ENNReal) (hD:D≠⊤):
    (∑'n:ℕ,D*ENNReal.ofReal ((n:ℝ)+1)^6*ENNReal.ofReal q^n)≠⊤:=by
  let f:=fun n:ℕ=>D.toReal*((n:ℝ)+1)^6*q^n
  have hF:Summable f:=by
    have H:Summable (fun n:ℕ=>D.toReal*(((n:ℝ)+1)^6*q^n)):=(polynomialGeometric_summable q hq hq1 6).mul_left D.toReal
    unfold f
    simpa only [mul_assoc] using H
  let g:=fun n:ℕ=>(f n).toNNReal
  have hg:∀n:ℕ,(g n:ℝ)=f n:=fun n=>Real.coe_toNNReal _ (by unfold f;positivity)
  have hG:Summable g:=NNReal.summable_coe.mp (by simp_rw [hg];exact hF)
  have e:∀n:ℕ,D*ENNReal.ofReal ((n:ℝ)+1)^6*ENNReal.ofReal q^n=(g n:ENNReal):=by
    intro n
    change _=ENNReal.ofReal (f n)
    unfold f
    rw [ENNReal.ofReal_mul (by positivity:0≤D.toReal*((n:ℝ)+1)^6),ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hD,ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_pow hq.le]
  simp_rw [e]
  exact ENNReal.tsum_coe_ne_top_iff_summable.mpr hG
theorem polynomialGeometricPower_tsum_ne_top (q:ℝ) (hq:0<q) (hq1:q<1) (D:ℝ) (hD:0≤D) (r:ℝ) (hr:0<r) (hr2:r<2):
    (∑'n:ℕ,ENNReal.ofReal (D*((n:ℝ)+1)^6)^(r/2)*(ENNReal.ofReal (q^n))^(1-r/2))≠⊤:=by
  let q':=q^(1-r/2)
  have hq':0<q':=Real.rpow_pos_of_pos hq _
  have hq1':q'<1:=Real.rpow_lt_one hq.le hq1 (by linarith)
  let d:=ENNReal.ofReal D^(r/2)
  have hd:d≠⊤:=(ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne
  apply ne_top_of_le_ne_top (polynomialGeometric_tsum_ne_top q' hq' hq1' d hd)
  apply ENNReal.tsum_le_tsum
  intro n
  have hZ:1≤ENNReal.ofReal ((n:ℝ)+1)^6:=by
    have H:1≤(n:ℝ)+1:=by linarith [show 0≤(n:ℝ) by positivity]
    have H':(1:ENNReal)≤ENNReal.ofReal ((n:ℝ)+1):=by exact_mod_cast ENNReal.ofReal_le_ofReal H
    simpa using pow_le_pow_left' H' 6
  have hPow:(ENNReal.ofReal (q^n))^(1-r/2)=ENNReal.ofReal q'^n:=by
    rw [ENNReal.ofReal_pow hq.le,←ENNReal.rpow_natCast,←ENNReal.rpow_mul,mul_comm (n:ℝ) (1-r/2),ENNReal.rpow_mul,ENNReal.rpow_natCast,ENNReal.ofReal_rpow_of_nonneg hq.le (by linarith)]
  rw [hPow,ENNReal.ofReal_mul hD,ENNReal.ofReal_pow (by positivity),ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact mul_le_mul_right' (mul_le_mul_left' (by simpa using ENNReal.rpow_le_rpow_of_exponent_le hZ (show r/2≤1 by linarith)) d) _
#print axioms polynomialGeometric_summable
#print axioms polynomialGeometric_tsum_ne_top
#print axioms polynomialGeometricPower_tsum_ne_top
end
end ASEP1D
