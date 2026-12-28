import ASEPActualPalmGraphAdjointEquality
open Filter Topology Set
namespace ASEPTwoPin
noncomputable section
open Classical

structure ActualPalmSuppliedSemigroup (ρ:ℝ) (p:Fin 4→ℝ) where
  P:ℝ→GlobalCloudL2→L[ℂ] GlobalCloudL2
  contract:∀t≥0,∀u,‖P t u‖≤‖u‖
  identity:∀u,P 0 u=u
  semigroup:∀a b:ℝ,0≤a→0≤b→∀u,P (a+b) u=P a (P b u)
  strongContinuous:∀u:GlobalCloudL2,ContinuousOn (fun x=>P x u) (Ici 0)
  cylinderFirstJump:∀(V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0),
      HasDerivWithinAt (fun t=>P t (actualPalmCylinderLp V g hG))
        (actualPalmCylinderGeneratorLp ρ p V g hG) (Ici 0) 0

theorem actualPalmSuppliedSemigroupCore (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (p:Fin 4→ℝ) (S:ActualPalmSuppliedSemigroup ρ p):
    (actualPalmCylinderGraph ρ p).topologicalClosure=actualPalmIntegralGeneratorGraph S.P S.strongContinuous:=
  actualPalmSemigroupCylinderGraphCore ρ hρ hρ1 p S.P S.contract S.identity S.semigroup S.strongContinuous S.cylinderFirstJump

theorem actualPalmSuppliedSemigroupResolventOnto (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (p:Fin 4→ℝ) (S:ActualPalmSuppliedSemigroup ρ p) (lam:ℝ) (hlam:0<lam):
    ∀f:GlobalCloudL2,∃z∈(actualPalmCylinderGraph ρ p).topologicalClosure,actualPalmGraphResolventMap lam z=f:=by
  have hEq:=actualPalmSuppliedSemigroupCore ρ hρ hρ1 p S
  apply actualPalmClosedGraphDenseResolventOnto ρ p lam hlam _ (Submodule.isClosed_topologicalClosure _) (Submodule.le_topologicalClosure _)
  · intro z hz
    rw [hEq] at hz
    exact actualPalmContractionGeneratorDissipative (fun t=>(S.P t).restrictScalars ℝ) S.contract S.identity z.1 z.2
      ((actualPalmIntegralGeneratorGraphDerivative S.P S.contract S.identity S.semigroup S.strongContinuous z).mp hz)
  · exact actualPalmCylinderResolventDenseFromContractionSemigroup ρ hρ hρ1 p lam hlam
      (fun t=>(S.P t).restrictScalars ℝ) S.contract S.identity S.semigroup S.strongContinuous S.cylinderFirstJump

theorem actualPalmBothCoreAndHilbertAdjoint (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ)
    (F:ActualPalmSuppliedSemigroup ρ p) (R:ActualPalmSuppliedSemigroup ρ (actualPalmReflectRate p)):
    (actualPalmCylinderGraph ρ p).topologicalClosure = actualPalmIntegralGeneratorGraph F.P F.strongContinuous ∧
    (actualPalmCylinderGraph ρ (actualPalmReflectRate p)).topologicalClosure = actualPalmIntegralGeneratorGraph R.P R.strongContinuous ∧
    (∀u v:GlobalCloudL2,HasDerivWithinAt (fun t=>R.P t u) v (Ici 0) 0 ↔
      ∀f g:GlobalCloudL2,HasDerivWithinAt (fun t=>F.P t f) g (Ici 0) 0→inner ℂ u g=inner ℂ v f):=by
  have hF:=actualPalmSuppliedSemigroupCore ρ hρ hρ1 p F
  have hR:=actualPalmSuppliedSemigroupCore ρ hρ hρ1 (actualPalmReflectRate p) R
  refine ⟨hF,hR,?_⟩
  intro u v
  rw [←actualPalmIntegralGeneratorGraphDerivative R.P R.contract R.identity R.semigroup R.strongContinuous (u,v),←hR]
  rw [actualPalmAdjointGraphEquality ρ p 1 (by norm_num)
    (actualPalmSuppliedSemigroupResolventOnto ρ hρ hρ1 (actualPalmReflectRate p) R 1 (by norm_num))
    (actualPalmSuppliedSemigroupResolventOnto ρ hρ hρ1 p F 1 (by norm_num))]
  constructor
  · intro h f g hg
    exact h (f,g) (by rw [hF];exact (actualPalmIntegralGeneratorGraphDerivative F.P F.contract F.identity F.semigroup F.strongContinuous (f,g)).mpr hg)
  · intro h b hb
    rw [hF] at hb
    exact h b.1 b.2 ((actualPalmIntegralGeneratorGraphDerivative F.P F.contract F.identity F.semigroup F.strongContinuous b).mp hb)

#print axioms actualPalmSuppliedSemigroupCore
#print axioms actualPalmSuppliedSemigroupResolventOnto
#print axioms actualPalmBothCoreAndHilbertAdjoint
end
end ASEPTwoPin
