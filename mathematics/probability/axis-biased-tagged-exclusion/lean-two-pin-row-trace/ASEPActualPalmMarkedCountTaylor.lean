import ASEPActualPalmMarkedCountGenerator
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedCountOnlyPoissonTaylorError (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (F:ActualPalmCountRegister→ℂ) (M:ℝ) (hM:∀c,‖F c‖≤M) (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i:Fin 4,p i))*t≤1/2) (u:ActualPalmMarkedState):
    ‖actualPalmMarkedArrowPoisson p S (fun z=>F z.2) t u-F u.2-(t:ℂ)*actualPalmMarkedCountOnlyGenerator p F u‖≤
      2*M*((8*(∑i:Fin 4,p i))*t)^2:=by
  let C:=8*(∑i:Fin 4,p i)
  let L:=actualPalmMarkedGeneratorLinear p S
  let f:ActualPalmMarkedObservable:=fun z=>F z.2
  let a:=fun k:ℕ=>(((t^k/(k.factorial:ℝ)):ℝ):ℂ)*(L^k) f u
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  have hM0:0≤M:=(norm_nonneg _).trans (hM u.2)
  have hsmall':C*t<1:=by linarith
  have hf:actualPalmMarkedSupport ∅ f:=fun _ _ _ _=>rfl
  have ha:∀k:ℕ,‖a k‖≤(C*t)^k*M:=by
    intro k
    unfold a
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤t^k/(k.factorial:ℝ))]
    calc
      _≤(t^k/(k.factorial:ℝ))*((C^k*((0+k).factorial:ℝ)/((0:ℕ).factorial:ℝ))*M):=
        mul_le_mul_of_nonneg_left (actualPalmMarkedGeneratorFactorialSup p hp S k 0 ∅ (by simp) f hf M (fun z=>hM z.2) u) (by positivity)
      _=_:=by simp only [zero_add,Nat.factorial_zero,Nat.cast_one,div_one,mul_pow];field_simp
  have hb:Summable (fun k:ℕ=>(C*t)^k*M):=(summable_geometric_of_lt_one (mul_nonneg hC ht) hsmall').mul_right M
  have hs:Summable a:=hb.of_norm_bounded ha
  have hnorm:Summable (fun k:ℕ=>‖a k‖):=hb.of_nonneg_of_le (fun _=>norm_nonneg _) ha
  have H:=hs.sum_add_tsum_nat_add 2
  have h0:a 0=F u.2:=by simp [a,L,f]
  have h1:a 1=(t:ℂ)*actualPalmMarkedCountOnlyGenerator p F u:=by simp [a,L,f,actualPalmMarkedCountOnlyFiniteGenerator]
  rw [Finset.sum_range_succ,Finset.sum_range_one,h0,h1] at H
  rw [actualPalmMarkedArrowPoissonLocalTaylor p hp S 0 ∅ (by simp) f hf M (fun z=>hM z.2) t ht hsmall' u]
  change ‖(∑'k,a k)-F u.2-(t:ℂ)*actualPalmMarkedCountOnlyGenerator p F u‖≤_
  rw [←H,show F u.2+(t:ℂ)*actualPalmMarkedCountOnlyGenerator p F u+(∑'k,a (k+2))-F u.2-(t:ℂ)*actualPalmMarkedCountOnlyGenerator p F u=(∑'k,a (k+2)) by ring]
  have htail:Summable (fun k:ℕ=>‖a (k+2)‖):=(summable_nat_add_iff 2).2 hnorm
  have hbtail:Summable (fun k:ℕ=>(C*t)^(k+2)*M):=(summable_nat_add_iff 2).2 hb
  calc
    _≤∑'k:ℕ,‖a (k+2)‖:=norm_tsum_le_tsum_norm htail
    _≤∑'k:ℕ,(C*t)^(k+2)*M:=Summable.tsum_le_tsum (fun k=>ha (k+2)) htail hbtail
    _=(C*t)^2*M*(1-C*t)⁻¹:=by
      simp_rw [pow_add,show ∀k:ℕ,(C*t)^k*(C*t)^2*M=(C*t)^2*M*(C*t)^k by intro k;ring]
      rw [tsum_mul_left,tsum_geometric_of_lt_one (mul_nonneg hC ht) hsmall']
    _≤_:=by
      have hden:0<1-C*t:=by linarith
      have hinv:(1-C*t)⁻¹≤2:=by
        rw [←one_div]
        apply (div_le_iff₀ hden).mpr
        linarith
      have H:=mul_le_mul_of_nonneg_left hinv (mul_nonneg (sq_nonneg (C*t)) hM0)
      change (C*t)^2*M*(1-C*t)⁻¹≤2*M*(C*t)^2
      exact H.trans_eq (by ring)

#print axioms actualPalmMarkedCountOnlyPoissonTaylorError
end
end ASEPTwoPin
