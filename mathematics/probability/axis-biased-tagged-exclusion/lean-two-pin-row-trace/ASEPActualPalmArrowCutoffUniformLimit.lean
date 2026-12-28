import ASEPActualPalmUniformSeriesConvergence
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

def actualPalmInfiniteLocalTaylor (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site)
    (g:Finset Site→ℂ) (t:ℝ) (η:Site→Bool):ℂ:=
  ∑'k:ℕ,(((t^k/(k.factorial:ℝ)):ℝ):ℂ)*actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ)))
    (actualPalmCylinderIterate ρ p V g k).1 (actualPalmCylinderIterate ρ p V g k).2 η

theorem actualPalmArrowCutoffUniformLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (V:Finset Site) (m d:ℕ) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (hd:actualDegreeAtMost d g) (hm:V.card≤2*m)
    (M:ℝ) (hM:∀η,‖actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η‖≤M)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i:Fin 4,p i))*t<1):
    ∀ε:ℝ,0<ε→∀ᶠn:ℕ in atTop,∀η:Site→Bool,
      ‖actualPalmFiniteArrowPoisson p (actualPalmArrowSquareCutoff n)
        (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g) t η-
        actualPalmInfiniteLocalTaylor ρ p V g t η‖<ε:=by
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualCylinderEval ρ s V g
  let C:=8*(∑i:Fin 4,p i)
  let b:=fun k:ℕ=>actualPalmTaylorEnvelope m (C*t) k*M
  let a:=fun n k:ℕ=>fun η:Site→Bool=>(((t^k/(k.factorial:ℝ)):ℝ):ℂ)*
    (actualPalmLocalGeneratorLinear p (actualPalmArrowSquareCutoff n)^k) F η
  let c:=fun k:ℕ=>fun η:Site→Bool=>(((t^k/(k.factorial:ℝ)):ℝ):ℂ)*
    actualCylinderEval ρ s (actualPalmCylinderIterate ρ p V g k).1 (actualPalmCylinderIterate ρ p V g k).2 η
  have hC:0≤C:=by unfold C;exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  have hb:Summable b:=(actualPalmTaylorEnvelopeSummable m (C*t) (mul_nonneg hC ht) hsmall).mul_right M
  have ha:∀n k η,‖a n k η‖≤b k:=by
    intro n k η
    unfold a b
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤t^k/(k.factorial:ℝ))]
    calc
      _≤(t^k/(k.factorial:ℝ))*((C^k*((m+k).factorial:ℝ)/(m.factorial:ℝ))*M):=
        mul_le_mul_of_nonneg_left (actualPalmLocalGeneratorFactorialSup p hp _ k m V hm F
          (actualPalmCylinderEvalObservableSupport ρ s V g) M hM η) (by positivity)
      _=_:=by unfold actualPalmTaylorEnvelope;rw [mul_pow];ring
  have he:∀k,∀ᶠn in atTop,a n k=c k:=by
    intro k
    filter_upwards [actualPalmArrowSquareCutoffPowerEventually ρ hρ hρ1 p V d g hG hd k] with n hn
    funext η
    unfold a c F
    rw [show (actualPalmLocalGeneratorLinear p (actualPalmArrowSquareCutoff n)^k) (actualCylinderEval ρ s V g) η=
      actualCylinderEval ρ s (actualPalmCylinderIterate ρ p V g k).1 (actualPalmCylinderIterate ρ p V g k).2 η from congrFun hn η]
  have hc:∀k η,‖c k η‖≤b k:=by
    intro k η
    obtain ⟨n,hn⟩:=(he k).exists
    rw [←hn]
    exact ha n k η
  intro ε hε
  filter_upwards [actualPalmUniformSeriesConvergence a c b hb ha hc he ε hε] with n hn
  intro η
  rw [actualPalmArrowPoissonLocalTaylor p hp _ m V hm F (actualPalmCylinderEvalObservableSupport ρ s V g) M hM t ht hsmall η]
  exact hn η

#print axioms actualPalmArrowCutoffUniformLimit
end
end ASEPTwoPin
