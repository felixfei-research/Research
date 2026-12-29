import ASEPActualPalmMarkedPoissonTaylor
import ASEPActualPalmCadlagJointMeasurable
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedPoissonSmallTimeUniformLimit (p:Fin 4→ℝ) (hp:∀i,0≤p i) (V:Finset Site) (m:ℕ)
    (hm:V.card≤2*m) (F:ActualPalmMarkedObservable) (hF:actualPalmMarkedSupport V F)
    (M:ℝ) (hM:∀u,‖F u‖≤M) (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i:Fin 4,p i))*t<1):
    ∃G:ActualPalmMarkedObservable,∀ε:ℝ,0<ε→∀ᶠn:ℕ in atTop,∀u:ActualPalmMarkedState,
      ‖actualPalmMarkedArrowPoisson p (actualPalmArrowSquareCutoff n) F t u-G u‖<ε:=by
  have H:∀k:ℕ,∃G:ActualPalmMarkedObservable,∀ᶠn:ℕ in atTop,(actualPalmMarkedGeneratorLinear p (actualPalmArrowSquareCutoff n)^k) F=G:=by
    intro k
    obtain ⟨W,G,hG,hE⟩:=actualPalmMarkedCutoffPowerEventually p V F hF k
    exact ⟨G,hE⟩
  choose g hg using H
  let C:=8*(∑i:Fin 4,p i)
  let b:=fun k:ℕ=>actualPalmTaylorEnvelope m (C*t) k*M
  let a:=fun n k:ℕ=>fun u:ActualPalmMarkedState=>(((t^k/(k.factorial:ℝ)):ℝ):ℂ)*
    (actualPalmMarkedGeneratorLinear p (actualPalmArrowSquareCutoff n)^k) F u
  let c:=fun k:ℕ=>fun u:ActualPalmMarkedState=>(((t^k/(k.factorial:ℝ)):ℝ):ℂ)*g k u
  have hC:0≤C:=by unfold C;exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  have hb:Summable b:=(actualPalmTaylorEnvelopeSummable m (C*t) (mul_nonneg hC ht) hsmall).mul_right M
  have ha:∀n k u,‖a n k u‖≤b k:=by
    intro n k u
    unfold a b
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤t^k/(k.factorial:ℝ))]
    calc
      _≤(t^k/(k.factorial:ℝ))*((C^k*((m+k).factorial:ℝ)/(m.factorial:ℝ))*M):=
        mul_le_mul_of_nonneg_left (actualPalmMarkedGeneratorFactorialSup p hp _ k m V hm F hF M hM u) (by positivity)
      _=_:=by unfold actualPalmTaylorEnvelope;rw [mul_pow];ring
  have he:∀k,∀ᶠn in atTop,a n k=c k:=by
    intro k
    filter_upwards [hg k] with n hn
    funext u
    unfold a c
    rw [show (actualPalmMarkedGeneratorLinear p (actualPalmArrowSquareCutoff n)^k) F u=g k u from congrFun hn u]
  have hc:∀k u,‖c k u‖≤b k:=by
    intro k u
    obtain ⟨n,hn⟩:=(he k).exists
    rw [←hn]
    exact ha n k u
  refine ⟨fun u=>∑'k,c k u,?_⟩
  intro ε hε
  filter_upwards [actualPalmUniformSeriesConvergence a c b hb ha hc he ε hε] with n hn
  intro u
  rw [actualPalmMarkedArrowPoissonLocalTaylor p hp _ m V hm F hF M hM t ht hsmall u]
  exact hn u

#print axioms actualPalmMarkedPoissonSmallTimeUniformLimit
end
end ASEPTwoPin
