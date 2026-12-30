import ASEP1DInitialBlockMaximal
import ASEP1DActualRankGridTightGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem initialRayClock_incrementBound (a:ℝ) (s t:NNReal):
    ((initialRayClock a (s+t)-initialRayClock a s:ℕ):ℝ)≤ |a| *(t:ℝ)+2:=by
  have hs:=initialRayClock_error a s
  have ht:=initialRayClock_error a (s+t)
  rw [abs_le] at hs ht
  rw [Nat.cast_sub (initialRayClock_mono a (le_self_add (a:=s) (b:=t))),NNReal.coe_add] at *
  linarith
theorem initialRayGrid_bound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (a:ℝ) (positive:Bool) (T:NNReal) (hT:0<T) (m:ℕ) (hm:0<m) (ε:ℝ) (he:0<ε):
    (palmMeasure ρ hρ hρ1) (actualPalmScaledGridModulusEvent
      (fun t η=>initialRaySum ρ η positive (initialRayClock a t)) T m ε)≤
      ENNReal.ofReal (3*(|a|+1)^2/ε^4*(1/(m:ℝ)+4/(T:ℝ)+4*(m:ℝ)/(T:ℝ)^2)):=by
  let μ:=palmMeasure ρ hρ hρ1
  let s:=fun j:Fin m=>(j.val:NNReal)*(T/(m:NNReal))
  let l:=fun j:Fin m=>initialRayClock a (s j)
  let r:=fun j:Fin m=>initialRayClock a (s j+T/(m:NNReal))
  let E:=fun j:Fin m=>{η|∃k:ℕ,l j≤k∧k≤r j∧ε*Real.sqrt (T:ℝ)< |initialRaySum ρ η positive k-initialRaySum ρ η positive (l j)|}
  have hT0:(0:ℝ)<T:=by exact_mod_cast hT
  have hm0:(0:ℝ)<m:=by exact_mod_cast hm
  have heT:0<ε*Real.sqrt (T:ℝ):=by positivity
  have hlr(j:Fin m):l j≤r j:=initialRayClock_mono a le_self_add
  have hsub:actualPalmScaledGridModulusEvent (fun t η=>initialRaySum ρ η positive (initialRayClock a t)) T m ε⊆⋃j:Fin m,E j:=by
    rintro η ⟨j,t,ht,hh⟩
    exact Set.mem_iUnion.mpr ⟨j,initialRayClock a (s j+t),initialRayClock_mono a le_self_add,initialRayClock_mono a (add_le_add_left ht _),hh⟩
  have hE(j:Fin m):μ (E j)≤ENNReal.ofReal (3*(|a| *((T:ℝ)/(m:ℝ))+2)^2/(ε*Real.sqrt (T:ℝ))^4):=by
    apply (initialRayDifference_maximal ρ hρ hρ1 positive (l j) (r j) (hlr j) (ε*Real.sqrt (T:ℝ)) heT).trans
    apply ENNReal.ofReal_le_ofReal
    have H:=initialRayClock_incrementBound a (s j) (T/(m:NNReal))
    push_cast at H
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) H 2) (by norm_num)) (by positivity)
  apply (measure_mono hsub).trans
  apply (measure_iUnion_le E).trans
  apply (ENNReal.tsum_le_tsum hE).trans
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,←ENNReal.ofReal_nsmul]
  apply ENNReal.ofReal_le_ofReal
  rw [nsmul_eq_mul]
  have hBound:|a| *((T:ℝ)/(m:ℝ))+2≤(|a|+1)*((T:ℝ)/(m:ℝ)+2):=by
    have H:0≤(T:ℝ)/(m:ℝ):=by positivity
    nlinarith [abs_nonneg a]
  have H:=pow_le_pow_left₀ (show 0≤|a| *((T:ℝ)/(m:ℝ))+2 by positivity) hBound 2
  have H2:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H (by norm_num:0≤(3:ℝ))) (show 0≤(ε*Real.sqrt (T:ℝ))^4 by positivity)) (Nat.cast_nonneg (α:=ℝ) m)
  apply H2.trans_eq
  rw [mul_pow,mul_pow,show (Real.sqrt (T:ℝ))^4=(T:ℝ)^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)]] 
  field_simp [hm0.ne',hT0.ne',he.ne']
  ring
theorem initialRay_gridTight (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (a:ℝ):
    asepAllHorizonGridTight (pathLaw S ρ hρ hρ1 p hp) (fun t ω=>initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  apply asepAllHorizonGridTightFromBound
  intro ε hε δ hδ
  refine ⟨3*(|a|+1)^2/ε^4,by positivity,?_⟩
  intro m hm
  filter_upwards [eventually_gt_atTop (0:NNReal)] with T hT
  let s:=fun j:Fin m=>(j.val:NNReal)*(T/(m:NNReal))
  let l:=fun j:Fin m=>initialRayClock a (s j)
  let r:=fun j:Fin m=>initialRayClock a (s j+T/(m:NNReal))
  let E:=fun j:Fin m=>{η|∃k:ℕ,l j≤k∧k≤r j∧ε*Real.sqrt (T:ℝ)< |initialRaySum ρ η (decide (0≤a)) k-initialRaySum ρ η (decide (0≤a)) (l j)|}
  have hE(j:Fin m):MeasurableSet (E j):=by
    have eq:E j=⋃k:ℕ,⋃(_h:l j≤k∧k≤r j),{η|ε*Real.sqrt (T:ℝ)< |initialRaySum ρ η (decide (0≤a)) k-initialRaySum ρ η (decide (0≤a)) (l j)|}:=by ext η;simp [E,Set.mem_iUnion,and_assoc]
    rw [eq]
    exact MeasurableSet.iUnion fun k=>MeasurableSet.iUnion fun _=>measurableSet_lt measurable_const (continuous_abs.measurable.comp ((initialRaySum_measurable _ _ _).sub (initialRaySum_measurable _ _ _)))
  have hMap:∀j:Fin m,μ ((fun ω=>envAt S ω 0)⁻¹'E j)=(palmMeasure ρ hρ hρ1) (E j):=by
    intro j
    rw [←Measure.map_apply (envAt_measurable S 0) (hE j),envAt_stationary S hS ρ hρ hρ1 p hp 0]
  have hsub:actualPalmScaledGridModulusEvent (fun t ω=>initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t)) T m ε⊆⋃j:Fin m,(fun ω=>envAt S ω 0)⁻¹'E j:=by
    rintro ω ⟨j,t,ht,hh⟩
    exact Set.mem_iUnion.mpr ⟨j,initialRayClock a (s j+t),initialRayClock_mono a le_self_add,initialRayClock_mono a (add_le_add_left ht _),hh⟩
  apply le_trans (measure_mono hsub) ((measure_iUnion_le _).trans ?_)
  change (∑' j:Fin m,μ ((fun ω=>envAt S ω 0)⁻¹'E j))≤_
  simp_rw [hMap]
  -- use the same summed finite-block estimate on this preimage union.
  have hT0:(0:ℝ)<T:=by exact_mod_cast hT
  have hm0:(0:ℝ)<m:=by exact_mod_cast hm
  have heT:0<ε*Real.sqrt (T:ℝ):=by positivity
  have hEach(j:Fin m):(palmMeasure ρ hρ hρ1) (E j)≤ENNReal.ofReal (3*(|a| *((T:ℝ)/(m:ℝ))+2)^2/(ε*Real.sqrt (T:ℝ))^4):=by
    apply (initialRayDifference_maximal ρ hρ hρ1 (decide (0≤a)) (l j) (r j) (initialRayClock_mono a le_self_add) (ε*Real.sqrt (T:ℝ)) heT).trans
    apply ENNReal.ofReal_le_ofReal
    have H:=initialRayClock_incrementBound a (s j) (T/(m:NNReal))
    push_cast at H
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) H 2) (by norm_num)) (by positivity)
  apply le_trans (ENNReal.tsum_le_tsum hEach)
  apply le_add_right
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,←ENNReal.ofReal_nsmul]
  apply ENNReal.ofReal_le_ofReal
  rw [nsmul_eq_mul]
  have hBound:|a| *((T:ℝ)/(m:ℝ))+2≤(|a|+1)*((T:ℝ)/(m:ℝ)+2):=by nlinarith [abs_nonneg a,show 0≤(T:ℝ)/(m:ℝ) by positivity]
  have H:=pow_le_pow_left₀ (show 0≤|a| *((T:ℝ)/(m:ℝ))+2 by positivity) hBound 2
  have H2:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H (by norm_num:0≤(3:ℝ))) (show 0≤(ε*Real.sqrt (T:ℝ))^4 by positivity)) (Nat.cast_nonneg (α:=ℝ) m)
  apply H2.trans_eq
  rw [mul_pow,mul_pow,show (Real.sqrt (T:ℝ))^4=(T:ℝ)^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)]]
  field_simp [hm0.ne',hT0.ne',hε.ne']
  ring
#print axioms initialRayClock_incrementBound
#print axioms initialRayGrid_bound
#print axioms initialRay_gridTight
end
end ASEP1D
