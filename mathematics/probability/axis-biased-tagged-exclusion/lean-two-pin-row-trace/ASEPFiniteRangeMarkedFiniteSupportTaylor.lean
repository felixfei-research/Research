import ASEPFiniteRangeMarkedEnvironmentMartingaleExactEnergy
import ASEPActualPalmMarkedFiniteSupportTaylor
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedFiniteSupportPoissonTaylorError (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (m:ℕ) (V:Finset Site) (hV:V.card≤2*m) (F:(ASEPFiniteRangeMarkedObservable D)) (hf:asepFiniteRangeMarkedSupport D V F)
    (M:ℝ) (hM:∀c,‖F c‖≤M) (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i∈D,p i))*t≤1/2) (u:(ASEPFiniteRangeMarkedState D)):
    ‖asepFiniteRangeMarkedArrowPoisson D p S F t u-F u-(t:ℂ)*asepFiniteRangeMarkedLocalGeneratorLinear D p S F u‖≤
      M*((8*(∑i∈D,p i))*t)^2*actualPalmMarkedTaylorTailConstant m:=by
  let C:=8*(∑i∈D,p i)
  let L:=asepFiniteRangeMarkedLocalGeneratorLinear D p S
  let a:=fun k:ℕ=>(((t^k/(k.factorial:ℝ)):ℝ):ℂ)*(L^k) F u
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  have hM0:0≤M:=(norm_nonneg _).trans (hM u)
  have hsmall':C*t<1:=by linarith
  have ha:∀k:ℕ,‖a k‖≤actualPalmTaylorEnvelope m (C*t) k*M:=by
    intro k
    unfold a
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤t^k/(k.factorial:ℝ))]
    calc
      _≤(t^k/(k.factorial:ℝ))*(((8*(∑i∈D,p i))^k*((m+k).factorial:ℝ)/(m.factorial:ℝ))*M):=
        mul_le_mul_of_nonneg_left (asepFiniteRangeMarkedLocalGeneratorFactorialSup D p hp S k m V hV F hf M hM u) (by positivity)
      _=_:=by unfold actualPalmTaylorEnvelope C;rw [mul_pow];ring
  have hb:Summable (fun k:ℕ=>actualPalmTaylorEnvelope m (C*t) k*M):=(actualPalmTaylorEnvelopeSummable m (C*t) (mul_nonneg hC ht) hsmall').mul_right M
  have hs:Summable a:=hb.of_norm_bounded ha
  have hnorm:Summable (fun k:ℕ=>‖a k‖):=hb.of_nonneg_of_le (fun _=>norm_nonneg _) ha
  have H:=hs.sum_add_tsum_nat_add 2
  have h0:a 0=F u:=by simp [a,L]
  have h1:a 1=(t:ℂ)*asepFiniteRangeMarkedLocalGeneratorLinear D p S F u:=by simp [a,L]
  rw [Finset.sum_range_succ,Finset.sum_range_one,h0,h1] at H
  rw [asepFiniteRangeMarkedArrowPoissonLocalTaylor D p hp S m V hV F hf M hM t ht hsmall' u]
  change ‖(∑'k,a k)-F u-(t:ℂ)*asepFiniteRangeMarkedLocalGeneratorLinear D p S F u‖≤_
  rw [←H,show F u+(t:ℂ)*asepFiniteRangeMarkedLocalGeneratorLinear D p S F u+(∑'k,a (k+2))-F u-(t:ℂ)*asepFiniteRangeMarkedLocalGeneratorLinear D p S F u=(∑'k,a (k+2)) by ring]
  have htail:Summable (fun k:ℕ=>‖a (k+2)‖):=(summable_nat_add_iff 2).2 hnorm
  have hbtail:Summable (fun k:ℕ=>(M*(C*t)^2)*(4*actualPalmTaylorEnvelope m (1/2) (k+2))):=
    (((summable_nat_add_iff 2).2 (actualPalmTaylorEnvelopeSummable m (1/2) (by norm_num) (by norm_num))).mul_left 4).mul_left _
  calc
    _≤∑'k:ℕ,‖a (k+2)‖:=norm_tsum_le_tsum_norm htail
    _≤∑'k:ℕ,(M*(C*t)^2)*(4*actualPalmTaylorEnvelope m (1/2) (k+2)):=Summable.tsum_le_tsum (fun k=>
      (ha (k+2)).trans ((mul_le_mul_of_nonneg_right (actualPalmMarkedTaylorEnvelopeTailBound m (C*t) (mul_nonneg hC ht) hsmall k) hM0).trans_eq (by ring))) htail hbtail
    _=_:=by rw [tsum_mul_left];rfl

theorem asepFiniteRangeMarkedFiniteSupportSemigroupTaylorError (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (m:ℕ) (V:Finset Site) (hV:V.card≤2*m) (F:(asepFiniteRangeMarkedSupClosure D)) (hf:asepFiniteRangeMarkedSupport D V F.1)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i∈D,p i))*t≤1/2) (u:(ASEPFiniteRangeMarkedState D)):
    let S:=fun i:Site=>actualPalmBulkAffectedSites V i
    ‖(asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht F).1 u-F.1 u-(t:ℂ)*asepFiniteRangeMarkedLocalGeneratorLinear D p S F.1 u‖≤
      ‖F‖*((8*(∑i∈D,p i))*t)^2*actualPalmMarkedTaylorTailConstant m:=by
  dsimp only
  let S:=fun i:Site=>actualPalmBulkAffectedSites V i
  let E:=asepFiniteRangeMarkedBoundedEval D u
  have H:=(E.continuous.tendsto _).comp (asepFiniteRangeMarkedInfiniteSupStepLimit D p hp t ht F)
  have H1:Tendsto (fun n:ℕ=>asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F.1 u) atTop
      (𝓝 ((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht F).1 u)):=H
  apply le_of_tendsto ((H1.sub tendsto_const_nhds).sub tendsto_const_nhds).norm
  let U:Finset Site:=D.biUnion S
  filter_upwards [asepFiniteRangeArrowSquareExhausts U] with n hn
  change ‖asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F.1 u-F.1 u-
    (t:ℂ)*asepFiniteRangeMarkedLocalGeneratorLinear D p S F.1 u‖≤_
  rw [asepFiniteRangeMarkedBoundedFiniteSemigroupApply,←asepFiniteRangeMarkedGeneratorCutoffExact D p (asepFiniteRangeArrowSquareCutoff n) S V F.1 hf
    (fun i hi x hx=>hn i (Finset.mem_biUnion.mpr ⟨i,hi,hx⟩)) (fun i _ _ h=>h)]
  exact asepFiniteRangeMarkedFiniteSupportPoissonTaylorError D p hp _ m V hV F.1 hf ‖F‖ (lp.norm_apply_le_norm (by simp) F.1) t ht hsmall u

#print axioms asepFiniteRangeMarkedFiniteSupportPoissonTaylorError
#print axioms asepFiniteRangeMarkedFiniteSupportSemigroupTaylorError
end
end ASEPTwoPin
