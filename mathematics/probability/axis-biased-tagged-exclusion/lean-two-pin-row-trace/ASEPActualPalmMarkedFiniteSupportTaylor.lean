import ASEPActualPalmMarkedEnvironmentMartingaleExactEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedTaylorTailConstant (m:ℕ):ℝ:=
  ∑'k:ℕ,4*actualPalmTaylorEnvelope m (1/2) (k+2)

theorem actualPalmMarkedTaylorTailConstantNonneg (m:ℕ):0≤actualPalmMarkedTaylorTailConstant m:=
  tsum_nonneg (fun k=>mul_nonneg (by norm_num) (actualPalmTaylorEnvelopeNonneg m (1/2) (by norm_num) (k+2)))

theorem actualPalmMarkedTaylorEnvelopeTailBound (m:ℕ) (r:ℝ) (hr:0≤r) (hsmall:r≤1/2) (k:ℕ):
    actualPalmTaylorEnvelope m r (k+2)≤r^2*(4*actualPalmTaylorEnvelope m (1/2) (k+2)):=by
  unfold actualPalmTaylorEnvelope
  have hpow:r^k≤(1/2:ℝ)^k:=pow_le_pow_left₀ hr hsmall _
  calc
    _=r^2*(r^k*((m+(k+2)).factorial:ℝ)/((m.factorial:ℝ)*((k+2).factorial:ℝ))):=by rw [pow_add];ring
    _≤r^2*((1/2:ℝ)^k*((m+(k+2)).factorial:ℝ)/((m.factorial:ℝ)*((k+2).factorial:ℝ))):=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)) (sq_nonneg _)
    _=_:=by rw [pow_add];ring

theorem actualPalmMarkedFiniteSupportPoissonTaylorError (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (m:ℕ) (V:Finset Site) (hV:V.card≤2*m) (F:ActualPalmMarkedObservable) (hf:actualPalmMarkedSupport V F)
    (M:ℝ) (hM:∀c,‖F c‖≤M) (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i:Fin 4,p i))*t≤1/2) (u:ActualPalmMarkedState):
    ‖actualPalmMarkedArrowPoisson p S F t u-F u-(t:ℂ)*actualPalmMarkedGeneratorLinear p S F u‖≤
      M*((8*(∑i:Fin 4,p i))*t)^2*actualPalmMarkedTaylorTailConstant m:=by
  let C:=8*(∑i:Fin 4,p i)
  let L:=actualPalmMarkedGeneratorLinear p S
  let a:=fun k:ℕ=>(((t^k/(k.factorial:ℝ)):ℝ):ℂ)*(L^k) F u
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  have hM0:0≤M:=(norm_nonneg _).trans (hM u)
  have hsmall':C*t<1:=by linarith
  have ha:∀k:ℕ,‖a k‖≤actualPalmTaylorEnvelope m (C*t) k*M:=by
    intro k
    unfold a
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤t^k/(k.factorial:ℝ))]
    calc
      _≤(t^k/(k.factorial:ℝ))*(((8*(∑i:Fin 4,p i))^k*((m+k).factorial:ℝ)/(m.factorial:ℝ))*M):=
        mul_le_mul_of_nonneg_left (actualPalmMarkedGeneratorFactorialSup p hp S k m V hV F hf M hM u) (by positivity)
      _=_:=by unfold actualPalmTaylorEnvelope C;rw [mul_pow];ring
  have hb:Summable (fun k:ℕ=>actualPalmTaylorEnvelope m (C*t) k*M):=(actualPalmTaylorEnvelopeSummable m (C*t) (mul_nonneg hC ht) hsmall').mul_right M
  have hs:Summable a:=hb.of_norm_bounded ha
  have hnorm:Summable (fun k:ℕ=>‖a k‖):=hb.of_nonneg_of_le (fun _=>norm_nonneg _) ha
  have H:=hs.sum_add_tsum_nat_add 2
  have h0:a 0=F u:=by simp [a,L]
  have h1:a 1=(t:ℂ)*actualPalmMarkedGeneratorLinear p S F u:=by simp [a,L]
  rw [Finset.sum_range_succ,Finset.sum_range_one,h0,h1] at H
  rw [actualPalmMarkedArrowPoissonLocalTaylor p hp S m V hV F hf M hM t ht hsmall' u]
  change ‖(∑'k,a k)-F u-(t:ℂ)*actualPalmMarkedGeneratorLinear p S F u‖≤_
  rw [←H,show F u+(t:ℂ)*actualPalmMarkedGeneratorLinear p S F u+(∑'k,a (k+2))-F u-(t:ℂ)*actualPalmMarkedGeneratorLinear p S F u=(∑'k,a (k+2)) by ring]
  have htail:Summable (fun k:ℕ=>‖a (k+2)‖):=(summable_nat_add_iff 2).2 hnorm
  have hbtail:Summable (fun k:ℕ=>(M*(C*t)^2)*(4*actualPalmTaylorEnvelope m (1/2) (k+2))):=
    (((summable_nat_add_iff 2).2 (actualPalmTaylorEnvelopeSummable m (1/2) (by norm_num) (by norm_num))).mul_left 4).mul_left _
  calc
    _≤∑'k:ℕ,‖a (k+2)‖:=norm_tsum_le_tsum_norm htail
    _≤∑'k:ℕ,(M*(C*t)^2)*(4*actualPalmTaylorEnvelope m (1/2) (k+2)):=Summable.tsum_le_tsum (fun k=>
      (ha (k+2)).trans ((mul_le_mul_of_nonneg_right (actualPalmMarkedTaylorEnvelopeTailBound m (C*t) (mul_nonneg hC ht) hsmall k) hM0).trans_eq (by ring))) htail hbtail
    _=_:=by rw [tsum_mul_left];rfl

theorem actualPalmMarkedFiniteSupportSemigroupTaylorError (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (m:ℕ) (V:Finset Site) (hV:V.card≤2*m) (F:actualPalmMarkedSupClosure) (hf:actualPalmMarkedSupport V F.1)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i:Fin 4,p i))*t≤1/2) (u:ActualPalmMarkedState):
    let S:=fun i:Fin 4=>actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))
    ‖(actualPalmMarkedInfiniteSupSemigroup p hp t ht F).1 u-F.1 u-(t:ℂ)*actualPalmMarkedGeneratorLinear p S F.1 u‖≤
      ‖F‖*((8*(∑i:Fin 4,p i))*t)^2*actualPalmMarkedTaylorTailConstant m:=by
  dsimp only
  let S:=fun i:Fin 4=>actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))
  let E:=actualPalmMarkedBoundedEval u
  have H:=(E.continuous.tendsto _).comp (actualPalmMarkedInfiniteSupStepLimit p hp t ht F)
  have H1:Tendsto (fun n:ℕ=>actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F.1 u) atTop
      (𝓝 ((actualPalmMarkedInfiniteSupSemigroup p hp t ht F).1 u)):=H
  apply le_of_tendsto ((H1.sub tendsto_const_nhds).sub tendsto_const_nhds).norm
  let U:Finset Site:=(Finset.univ:Finset (Fin 4)).biUnion S
  filter_upwards [actualPalmArrowSquareExhausts U] with n hn
  change ‖actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F.1 u-F.1 u-
    (t:ℂ)*actualPalmMarkedGeneratorLinear p S F.1 u‖≤_
  rw [actualPalmMarkedBoundedFiniteSemigroupApply,←actualPalmMarkedGeneratorCutoffExact p (actualPalmArrowSquareCutoff n) S V F.1 hf
    (fun i x hx=>hn i (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)) (fun i _ h=>h)]
  exact actualPalmMarkedFiniteSupportPoissonTaylorError p hp _ m V hV F.1 hf ‖F‖ (lp.norm_apply_le_norm (by simp) F.1) t ht hsmall u

#print axioms actualPalmMarkedTaylorTailConstantNonneg
#print axioms actualPalmMarkedTaylorEnvelopeTailBound
#print axioms actualPalmMarkedFiniteSupportPoissonTaylorError
#print axioms actualPalmMarkedFiniteSupportSemigroupTaylorError
end
end ASEPTwoPin
