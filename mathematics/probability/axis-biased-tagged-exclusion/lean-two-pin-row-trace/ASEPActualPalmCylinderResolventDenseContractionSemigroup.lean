import ASEPActualPalmSemigroupDerivativePropagation
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmCylinderResolventDenseFromContractionSemigroup (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (p:Fin 4→ℝ) (lam:ℝ) (hlam:0<lam) (P:ℝ→GlobalCloudL2→L[ℝ] GlobalCloudL2)
    (hP:∀t≥0,∀u,‖P t u‖≤‖u‖) (hP0:∀u,P 0 u=u)
    (hSem:∀a b:ℝ,0≤a→0≤b→∀u,P (a+b) u=P a (P b u))
    (hCont:∀u:GlobalCloudL2,ContinuousOn (fun x=>P x u) (Set.Ici 0))
    (h0:∀(V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0),
      HasDerivWithinAt (fun t=>P t (actualPalmCylinderLp V g hG))
        (actualPalmCylinderGeneratorLp ρ p V g hG) (Set.Ici 0) 0):
    (actualPalmCylinderResolventRange ρ p lam).topologicalClosure=⊤:=by
  apply actualPalmCylinderResolventDenseFromFirstDerivative ρ hρ hρ1 p (fun t u=>P t u) lam hlam hP hP0
  intro V m g hG hm h t ht n x hx
  let q:=actualPalmCylinderIterate ρ p V g n
  have hq:∀B,¬B⊆q.1→q.2 B=0:=(actualPalmCylinderIterateSupportDegree ρ p V m g hG hm n).1
  let un:=actualPalmCylinderIterateLp ρ p V m g hG hm n
  let un1:=actualPalmCylinderIterateLp ρ p V m g hG hm (n+1)
  have H0:HasDerivWithinAt (fun t=>P t un) un1 (Set.Ici 0) 0:=h0 q.1 q.2 hq
  have H:=actualPalmContractionDerivativePropagation P hP hP0 hSem hCont un un1 H0 t x hx
  let L:GlobalCloudL2→L[ℝ] ℝ:=Complex.reCLM.comp ((innerSL ℂ h).restrictScalars ℝ)
  have Hd:=L.hasFDerivAt.comp_hasDerivWithinAt x H
  exact Hd

#print axioms actualPalmCylinderResolventDenseFromContractionSemigroup
end
end ASEPTwoPin
