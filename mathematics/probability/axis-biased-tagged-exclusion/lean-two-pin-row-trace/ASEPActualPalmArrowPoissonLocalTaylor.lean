import ASEPActualPalmArrowBinomialExpansion
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

theorem actualPalmComplexSummableProduct (a b:ℕ→ℂ) (ha:Summable a) (hb:Summable b):
    Summable (fun z:ℕ×ℕ=>a z.1*b z.2):=by
  have hna:Summable (fun n:ℕ=>‖a n‖):=summable_norm_iff.mpr ha
  have hnb:Summable (fun n:ℕ=>‖b n‖):=summable_norm_iff.mpr hb
  have hprod:Summable (fun z:ℕ×ℕ=>‖a z.1‖*‖b z.2‖):=by
    apply (summable_prod_of_nonneg (f:=fun z:ℕ×ℕ=>‖a z.1‖*‖b z.2‖) (fun z=>mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    constructor
    · intro n
      change Summable (fun k:ℕ=>‖a n‖*‖b k‖)
      exact hnb.mul_left ‖a n‖
    · have he:∀n:ℕ,(∑'k:ℕ,‖a n‖*‖b k‖)=‖a n‖*(∑'k:ℕ,‖b k‖):=fun n=>tsum_mul_left
      simp_rw [he]
      exact hna.mul_right (∑'k:ℕ,‖b k‖)
  exact hprod.of_norm_bounded (fun z=>by rw [norm_mul])

theorem actualPalmLocalGeneratorTaylorSummable (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (m:ℕ) (V:Finset Site) (hV:V.card≤2*m) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M) (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i:Fin 4,p i))*t<1) (η:Site→Bool):
    Summable (fun n:ℕ=>(((t^n/(n.factorial:ℝ)):ℝ):ℂ)*(actualPalmLocalGeneratorLinear p S^n) F η):=by
  let C:=8*(∑i:Fin 4,p i)
  have hC:0≤C:=by unfold C; exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _=>hp i))
  apply ((actualPalmTaylorEnvelopeSummable m (C*t) (mul_nonneg hC ht) hsmall).mul_right M).of_norm_bounded
  intro n
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤t^n/(n.factorial:ℝ))]
  calc
    _≤(t^n/(n.factorial:ℝ))*((C^n*((m+n).factorial:ℝ)/(m.factorial:ℝ))*M):=
      mul_le_mul_of_nonneg_left (actualPalmLocalGeneratorFactorialSup p hp S n m V hV F hF M hM η) (by positivity)
    _=_:=by unfold actualPalmTaylorEnvelope;rw [mul_pow];ring

theorem actualPalmArrowPoissonLocalTaylor (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (m:ℕ) (V:Finset Site) (hV:V.card≤2*m) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M) (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i:Fin 4,p i))*t<1) (η:Site→Bool):
    actualPalmFiniteArrowPoisson p S F t η=
      ∑'n:ℕ,(((t^n/(n.factorial:ℝ)):ℝ):ℂ)*(actualPalmLocalGeneratorLinear p S^n) F η:=by
  let R:=actualPalmFiniteArrowRate p S
  let L:=actualPalmLocalGeneratorLinear p S
  let a:=fun n:ℕ=>(((t^n/(n.factorial:ℝ)):ℝ):ℂ)*(L^n) F η
  let b:=fun n:ℕ=>((((R*t)^n/(n.factorial:ℝ)):ℝ):ℂ)
  have ha:Summable a:=actualPalmLocalGeneratorTaylorSummable p hp S m V hV F hF M hM t ht hsmall η
  have hb:Summable b:=Complex.summable_ofReal.mpr (Real.summable_pow_div_factorial (R*t))
  have hs:=ha.tsum_mul_tsum_eq_tsum_sum_range hb (actualPalmComplexSummableProduct a b ha hb)
  have hterm:∀n:ℕ,∑k∈Finset.range (n+1),a k*b (n-k)=
      (((t^n/(n.factorial:ℝ)):ℝ):ℂ)*actualPalmFiniteArrowIterate p S F n η:=by
    intro n
    rw [actualPalmArrowBinomialExpansion p S F n η,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn:k≤n:=by have h:=Finset.mem_range.mp hk;omega
    have hfact:((n.choose k:ℕ):ℂ)*(k.factorial:ℂ)*((n-k).factorial:ℂ)=(n.factorial:ℂ):=by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hex:(t:ℂ)^k*(t:ℂ)^(n-k)=(t:ℂ)^n:=by rw [←pow_add,Nat.add_sub_of_le hkn]
    unfold a b
    push_cast
    rw [mul_pow]
    have h1:(k.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
    have h2:((n-k).factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (n-k)
    have h3:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
    calc
      _=(t:ℂ)^n*(L^k) F η*(R:ℂ)^(n-k)*(n.factorial:ℂ):=by rw [←hex];ring
      _=_:=by rw [←hfact];ring
  have hbs:(∑'n:ℕ,b n)=(Real.exp (R*t):ℂ):=by
    unfold b;rw [←Complex.ofReal_tsum,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  simp_rw [hterm] at hs
  rw [hbs] at hs
  unfold actualPalmFiniteArrowPoisson
  change (Real.exp (-(R*t)):ℂ)*(∑'n:ℕ,(((t^n/(n.factorial:ℝ)):ℝ):ℂ)*actualPalmFiniteArrowIterate p S F n η)=∑'n,a n
  rw [←hs]
  have he:(Real.exp (-(R*t)):ℂ)*(Real.exp (R*t):ℂ)=1:=by rw [←Complex.ofReal_mul,Real.exp_neg,inv_mul_cancel₀ (Real.exp_ne_zero _),Complex.ofReal_one]
  calc
    _=(Real.exp (-(R*t)):ℂ)*(Real.exp (R*t):ℂ)*(∑'n,a n):=by ring
    _=_:=by rw [he,one_mul]

#print axioms actualPalmComplexSummableProduct
#print axioms actualPalmLocalGeneratorTaylorSummable
#print axioms actualPalmArrowPoissonLocalTaylor
end
end ASEPTwoPin
