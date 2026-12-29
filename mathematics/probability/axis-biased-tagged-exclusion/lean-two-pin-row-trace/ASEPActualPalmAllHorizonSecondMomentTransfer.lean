import ASEPActualPalmMarkedTaggedKVVectorNondegenerateFCLTData
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmAllHorizonSecondMomentTransfer (E:NNReal→ℝ) (hE:∀t,0≤E t)
    (h:∀τ:ℕ→NNReal,(∀n,τ n≤actualPalmMarkedKVTime n)→
      Tendsto (fun n=>actualPalmMarkedKVMass n*E (τ n)) atTop (𝓝 0)):
    Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*E T) atTop (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let τ:ℕ→NNReal:=fun n=>if hbad:∃t:NNReal,t≤actualPalmMarkedKVTime n∧ε/2≤actualPalmMarkedKVMass n*E t then
      Classical.choose hbad else 0
  have hτ:∀n,τ n≤actualPalmMarkedKVTime n:=by
    intro n;unfold τ;split
    · rename_i hh
      exact (Classical.choose_spec hh).1
    · exact zero_le _
  obtain ⟨N,hN⟩:=eventually_atTop.mp (Metric.tendsto_nhds.mp (h τ hτ) (ε/2) (by positivity))
  have hGood(n:ℕ)(hn:N≤n)(t:NNReal)(ht:t≤actualPalmMarkedKVTime n):actualPalmMarkedKVMass n*E t<ε/2:=by
    apply lt_of_not_ge
    intro hbad
    let H:∃s:NNReal,s≤actualPalmMarkedKVTime n∧ε/2≤actualPalmMarkedKVMass n*E s:=⟨t,ht,hbad⟩
    have h0:=hN n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (actualPalmMarkedKVMassPositive n).le (hE _))] at h0
    unfold τ at h0
    rw [dif_pos H] at h0
    exact (not_lt_of_ge (Classical.choose_spec H).2) h0
  filter_upwards [eventually_ge_atTop (max 1 (N:NNReal))] with T hT
  let n:=⌊(T:ℝ)⌋₊
  have h1:1≤T:=(le_max_left _ _).trans hT
  have hTpos:0<(T:ℝ):=by exact_mod_cast zero_lt_one.trans_le h1
  have hn:N≤n:=Nat.le_floor (by exact_mod_cast (le_max_right _ _).trans hT)
  have ht:T≤actualPalmMarkedKVTime n:=by
    unfold actualPalmMarkedKVTime
    exact_mod_cast (Nat.lt_floor_add_one (T:ℝ)).le
  have htn:(actualPalmMarkedKVTime n:ℝ)≤2*(T:ℝ):=by
    have hfloor:=Nat.floor_le (show 0≤(T:ℝ) from T.2)
    unfold actualPalmMarkedKVTime
    push_cast
    have h1':1≤(T:ℝ):=by exact_mod_cast h1
    linarith
  have H:=hGood n hn T ht
  have hm:actualPalmMarkedKVMass n=(actualPalmMarkedKVTime n:ℝ)⁻¹:=eq_inv_of_mul_eq_one_left (actualPalmMarkedKVMassTimeProduct n)
  have hprod:((T:ℝ)⁻¹*E T)≤2*(actualPalmMarkedKVMass n*E T):=by
    rw [hm,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hE _)
    have hp:0<(actualPalmMarkedKVTime n:ℝ):=by unfold actualPalmMarkedKVTime;positivity
    rw [show (2:ℝ)*(actualPalmMarkedKVTime n:ℝ)⁻¹=2/(actualPalmMarkedKVTime n:ℝ) by ring]
    rw [inv_eq_one_div,div_le_div_iff₀ hTpos hp]
    linarith
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤(T:ℝ)⁻¹*E T from mul_nonneg (inv_nonneg.mpr T.2) (hE T))]
  linarith
#print axioms actualPalmAllHorizonSecondMomentTransfer
end
end ASEPTwoPin
