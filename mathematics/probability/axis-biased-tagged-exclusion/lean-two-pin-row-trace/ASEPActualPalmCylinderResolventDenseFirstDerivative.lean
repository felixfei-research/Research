import ASEPActualPalmScalarFirstDerivativeChain
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmCylinderResolventDenseFromFirstDerivative (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ)
    (P:ℝ→GlobalCloudL2→GlobalCloudL2) (lam:ℝ) (hlam:0<lam)
    (hP:∀t≥0,∀u,‖P t u‖≤‖u‖) (hP0:∀u,P 0 u=u)
    (hFirst:∀(V:Finset Site) (m:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (hm:actualDegreeAtMost m g)
      (h:GlobalCloudL2) (t:ℝ),0<t→∀n:ℕ,∀x∈Set.Icc 0 t,
      HasDerivWithinAt (fun y=>(inner ℂ h (P y (actualPalmCylinderIterateLp ρ p V m g hG hm n))).re)
       ((inner ℂ h (P x (actualPalmCylinderIterateLp ρ p V m g hG hm (n+1)))).re) (Set.Icc 0 t) x):
    (actualPalmCylinderResolventRange ρ p lam).topologicalClosure=⊤:=by
  apply actualPalmCylinderResolventDenseFromWithinDerivativesSmooth ρ hρ hρ1 p P lam hlam hP hP0
  · intro V g hG h t ht
    have hm:actualDegreeAtMost V.card g:=by
      intro B hB
      apply hG
      intro hb
      have hc:=Finset.card_le_card hb
      omega
    let F:=fun n:ℕ=>fun x:ℝ=>(inner ℂ h (P x (actualPalmCylinderIterateLp ρ p V V.card g hG hm n))).re
    exact (actualPalmScalarDerivativeChain (Set.Icc 0 t) (uniqueDiffOn_Icc ht) F
      (hFirst V V.card g hG hm h t ht)).1 0
  · intro V m g hG hm h t ht n x hx
    let F:=fun n:ℕ=>fun x:ℝ=>(inner ℂ h (P x (actualPalmCylinderIterateLp ρ p V m g hG hm n))).re
    have H:=(actualPalmScalarDerivativeChain (Set.Icc 0 t) (uniqueDiffOn_Icc ht) F
      (hFirst V m g hG hm h t ht)).2 0 n x hx
    simpa only [F,zero_add] using H

#print axioms actualPalmCylinderResolventDenseFromFirstDerivative
end
end ASEPTwoPin
