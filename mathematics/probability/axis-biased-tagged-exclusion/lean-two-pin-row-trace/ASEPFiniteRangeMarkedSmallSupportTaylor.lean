import ASEPFiniteRangeMarkedInitialPathLaw
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedSmallSupportPoissonTaylorError (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (V:Finset Site) (hV:V.card≤2) (F:(ASEPFiniteRangeMarkedObservable D)) (hf:asepFiniteRangeMarkedSupport D V F) (M:ℝ) (hM:∀c,‖F c‖≤M) (t:ℝ) (ht:0≤t) (hsmall:(16*(∑i∈D,p i))*t≤1/2) (u:(ASEPFiniteRangeMarkedState D)):
    ‖asepFiniteRangeMarkedArrowPoisson D p S F t u-F u-(t:ℂ)*asepFiniteRangeMarkedLocalGeneratorLinear D p S F u‖≤
      2*M*((16*(∑i∈D,p i))*t)^2:=by
  let C:=16*(∑i∈D,p i)
  let L:=asepFiniteRangeMarkedLocalGeneratorLinear D p S
  let f:(ASEPFiniteRangeMarkedObservable D):=F
  let a:=fun k:ℕ=>(((t^k/(k.factorial:ℝ)):ℝ):ℂ)*(L^k) f u
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  have hM0:0≤M:=(norm_nonneg _).trans (hM u)
  have hsmall':C*t<1:=by linarith
  have ha:∀k:ℕ,‖a k‖≤(C*t)^k*M:=by
    intro k
    unfold a
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤t^k/(k.factorial:ℝ))]
    calc
      _≤(t^k/(k.factorial:ℝ))*(((8*(∑i∈D,p i))^k*((1+k).factorial:ℝ)/((1:ℕ).factorial:ℝ))*M):=
        mul_le_mul_of_nonneg_left (asepFiniteRangeMarkedLocalGeneratorFactorialSup D p hp S k 1 V (by simpa using hV) f hf M hM u) (by positivity)
      _=((8*(∑i∈D,p i))*t)^k*(k+1)*M:=by
        rw [show 1+k=k+1 by omega,Nat.factorial_succ]
        push_cast
        norm_num
        rw [mul_pow]
        field_simp
        simp only [mul_pow]
        ring
      _≤(C*t)^k*M:=by
        have Hnat:∀k:ℕ,k+1≤2^k:=by
          intro k;induction k with
          | zero=>simp
          | succ k ih=>rw [pow_succ];omega
        have Hcast:(k:ℝ)+1≤(2:ℝ)^k:=by exact_mod_cast Hnat k
        have hb0:0≤8*(∑i∈D,p i)*t:=mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)) ht
        calc
          _≤((8*(∑i∈D,p i))*t)^k*2^k*M:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hcast (pow_nonneg hb0 _)) hM0
          _=_:=by unfold C;rw [←mul_pow];congr 2;ring
  have hb:Summable (fun k:ℕ=>(C*t)^k*M):=(summable_geometric_of_lt_one (mul_nonneg hC ht) hsmall').mul_right M
  have hs:Summable a:=hb.of_norm_bounded ha
  have hnorm:Summable (fun k:ℕ=>‖a k‖):=hb.of_nonneg_of_le (fun _=>norm_nonneg _) ha
  have H:=hs.sum_add_tsum_nat_add 2
  have h0:a 0=F u:=by simp [a,L,f]
  have h1:a 1=(t:ℂ)*asepFiniteRangeMarkedLocalGeneratorLinear D p S F u:=by simp [a,L,f]
  rw [Finset.sum_range_succ,Finset.sum_range_one,h0,h1] at H
  have hsmall8:(8*(∑i∈D,p i))*t<1:=by
    have H:(16*(∑i∈D,p i))*t=2*((8*(∑i∈D,p i))*t):=by ring
    linarith
  rw [asepFiniteRangeMarkedArrowPoissonLocalTaylor D p hp S 1 V (by simpa using hV) f hf M hM t ht hsmall8 u]
  change ‖(∑'k,a k)-F u-(t:ℂ)*asepFiniteRangeMarkedLocalGeneratorLinear D p S F u‖≤_
  rw [←H,show F u+(t:ℂ)*asepFiniteRangeMarkedLocalGeneratorLinear D p S F u+(∑'k,a (k+2))-F u-(t:ℂ)*asepFiniteRangeMarkedLocalGeneratorLinear D p S F u=(∑'k,a (k+2)) by ring]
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

#print axioms asepFiniteRangeMarkedSmallSupportPoissonTaylorError
end
end ASEPTwoPin
