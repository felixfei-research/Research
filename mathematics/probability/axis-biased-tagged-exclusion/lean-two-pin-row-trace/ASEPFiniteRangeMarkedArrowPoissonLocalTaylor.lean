import ASEPFiniteRangeMarkedArrowBinomialExpansion
import ASEPActualPalmArrowPoissonLocalTaylor
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000


theorem asepFiniteRangeMarkedLocalGeneratorTaylorSummable (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (m:ℕ) (V:Finset Site) (hV:V.card≤2*m) (F:ASEPFiniteRangeMarkedObservable D) (hF:asepFiniteRangeMarkedSupport D V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M) (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i∈D,p i))*t<1) (η:ASEPFiniteRangeMarkedState D):
    Summable (fun n:ℕ=>(((t^n/(n.factorial:ℝ)):ℝ):ℂ)*(asepFiniteRangeMarkedLocalGeneratorLinear D p S^n) F η):=by
  let C:=8*(∑i∈D,p i)
  have hC:0≤C:=by unfold C; exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _=>hp i))
  apply ((actualPalmTaylorEnvelopeSummable m (C*t) (mul_nonneg hC ht) hsmall).mul_right M).of_norm_bounded
  intro n
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤t^n/(n.factorial:ℝ))]
  calc
    _≤(t^n/(n.factorial:ℝ))*((C^n*((m+n).factorial:ℝ)/(m.factorial:ℝ))*M):=
      mul_le_mul_of_nonneg_left (asepFiniteRangeMarkedLocalGeneratorFactorialSup D p hp S n m V hV F hF M hM η) (by positivity)
    _=_:=by unfold actualPalmTaylorEnvelope;rw [mul_pow];ring

theorem asepFiniteRangeMarkedArrowPoissonLocalTaylor (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (m:ℕ) (V:Finset Site) (hV:V.card≤2*m) (F:ASEPFiniteRangeMarkedObservable D) (hF:asepFiniteRangeMarkedSupport D V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M) (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i∈D,p i))*t<1) (η:ASEPFiniteRangeMarkedState D):
    asepFiniteRangeMarkedArrowPoisson D p S F t η=
      ∑'n:ℕ,(((t^n/(n.factorial:ℝ)):ℝ):ℂ)*(asepFiniteRangeMarkedLocalGeneratorLinear D p S^n) F η:=by
  let R:=asepFiniteRangeFiniteArrowRate D p S
  let L:=asepFiniteRangeMarkedLocalGeneratorLinear D p S
  let a:=fun n:ℕ=>(((t^n/(n.factorial:ℝ)):ℝ):ℂ)*(L^n) F η
  let b:=fun n:ℕ=>((((R*t)^n/(n.factorial:ℝ)):ℝ):ℂ)
  have ha:Summable a:=asepFiniteRangeMarkedLocalGeneratorTaylorSummable D p hp S m V hV F hF M hM t ht hsmall η
  have hb:Summable b:=Complex.summable_ofReal.mpr (Real.summable_pow_div_factorial (R*t))
  have hs:=ha.tsum_mul_tsum_eq_tsum_sum_range hb (actualPalmComplexSummableProduct a b ha hb)
  have hterm:∀n:ℕ,∑k∈Finset.range (n+1),a k*b (n-k)=
      (((t^n/(n.factorial:ℝ)):ℝ):ℂ)*asepFiniteRangeMarkedArrowIterate D p S F n η:=by
    intro n
    rw [asepFiniteRangeMarkedArrowBinomialExpansion D p S F n η,Finset.mul_sum]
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
  unfold asepFiniteRangeMarkedArrowPoisson
  change (Real.exp (-(R*t)):ℂ)*(∑'n:ℕ,(((t^n/(n.factorial:ℝ)):ℝ):ℂ)*asepFiniteRangeMarkedArrowIterate D p S F n η)=∑'n,a n
  rw [←hs]
  have he:(Real.exp (-(R*t)):ℂ)*(Real.exp (R*t):ℂ)=1:=by rw [←Complex.ofReal_mul,Real.exp_neg,inv_mul_cancel₀ (Real.exp_ne_zero _),Complex.ofReal_one]
  calc
    _=(Real.exp (-(R*t)):ℂ)*(Real.exp (R*t):ℂ)*(∑'n,a n):=by ring
    _=_:=by rw [he,one_mul]

#print axioms asepFiniteRangeMarkedLocalGeneratorTaylorSummable
#print axioms asepFiniteRangeMarkedArrowPoissonLocalTaylor
end
end ASEPTwoPin
