import ASEPActualPalmSemigroupGeneratorGraph
open Filter Topology Set MeasureTheory intervalIntegral
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmSemigroupCylinderGraphCore (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (p:Fin 4→ℝ) (P:ℝ→GlobalCloudL2→L[ℂ] GlobalCloudL2)
    (hP:∀t≥0,∀u,‖P t u‖≤‖u‖) (hP0:∀u,P 0 u=u)
    (hSem:∀a b:ℝ,0≤a→0≤b→∀u,P (a+b) u=P a (P b u))
    (hCont:∀u:GlobalCloudL2,ContinuousOn (fun x=>P x u) (Ici 0))
    (h0:∀(V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0),
      HasDerivWithinAt (fun t=>P t (actualPalmCylinderLp V g hG))
        (actualPalmCylinderGeneratorLp ρ p V g hG) (Ici 0) 0):
    (actualPalmCylinderGraph ρ p).topologicalClosure=actualPalmIntegralGeneratorGraph P hCont:=by
  let Q:=fun t=>(P t).restrictScalars ℝ
  apply actualPalmGraphCoreFromDenseResolvent ρ p 1 (by norm_num) _
    (actualPalmIntegralGeneratorGraphClosed P hP hCont)
  · rw [actualPalmCylinderGraph,Submodule.span_le]
    rintro z ⟨V,g,hG,rfl⟩
    exact (actualPalmIntegralGeneratorGraphDerivative P hP hP0 hSem hCont _).mpr (h0 V g hG)
  · intro z hz
    exact actualPalmContractionGeneratorDissipative Q hP hP0 z.1 z.2
      ((actualPalmIntegralGeneratorGraphDerivative P hP hP0 hSem hCont z).mp hz)
  · exact actualPalmCylinderResolventDenseFromContractionSemigroup ρ hρ hρ1 p 1 (by norm_num) Q hP hP0 hSem hCont h0

theorem actualPalmSemigroupCylinderCoreActualDerivative (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (p:Fin 4→ℝ) (P:ℝ→GlobalCloudL2→L[ℂ] GlobalCloudL2)
    (hP:∀t≥0,∀u,‖P t u‖≤‖u‖) (hP0:∀u,P 0 u=u)
    (hSem:∀a b:ℝ,0≤a→0≤b→∀u,P (a+b) u=P a (P b u))
    (hCont:∀u:GlobalCloudL2,ContinuousOn (fun x=>P x u) (Ici 0))
    (h0:∀(V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0),
      HasDerivWithinAt (fun t=>P t (actualPalmCylinderLp V g hG))
        (actualPalmCylinderGeneratorLp ρ p V g hG) (Ici 0) 0)
    (u v:GlobalCloudL2):
    (u,v)∈(actualPalmCylinderGraph ρ p).topologicalClosure↔
      HasDerivWithinAt (fun t=>P t u) v (Ici 0) 0:=by
  rw [actualPalmSemigroupCylinderGraphCore ρ hρ hρ1 p P hP hP0 hSem hCont h0]
  exact actualPalmIntegralGeneratorGraphDerivative P hP hP0 hSem hCont _

#print axioms actualPalmSemigroupCylinderGraphCore
#print axioms actualPalmSemigroupCylinderCoreActualDerivative
end
end ASEPTwoPin
