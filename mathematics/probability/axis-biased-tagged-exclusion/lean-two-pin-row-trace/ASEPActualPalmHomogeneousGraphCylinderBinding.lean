import ASEPActualPalmHomogeneousGraphContinuous
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmHomogeneousGraphCylinderExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m n:ℕ) (hn:n≤m) (V:Finset Site) (f:GlobalCloudL2)
    (hF:∀B,B.card≠n→f B=0) (hs:∀B,¬B⊆V→f B=0):
    actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n f hn=
      (f,actualPalmCylinderGeneratorLp ρ p V f hs):=by
  let a:=actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n f hn
  let b:GlobalCloudL2×GlobalCloudL2:=(f,actualPalmCylinderGeneratorLp ρ p V f hs)
  have he:actualPalmCylinderLp V f hs=f:=by apply lp.ext;funext B;rfl
  have hb:b∈actualPalmDegreeGraph ρ p m:=by
    constructor
    · rw [←show (actualPalmCylinderLp V f hs,actualPalmCylinderGeneratorLp ρ p V f hs)=b from Prod.ext he rfl]
      exact Submodule.subset_span ⟨V,f,hs,rfl⟩
    · intro B hB;exact hF B (by omega)
  have h1:a.1=b.1:=by
    apply lp.ext;funext B
    change actualCloudDegreeRestriction f n B=f B
    unfold actualCloudDegreeRestriction
    split_ifs with hB
    · rfl
    · exact (hF B hB).symm
  exact Prod.ext h1 (actualPalmDegreeGraphSecondUnique ρ hρ hρ1 p hp hpos m a b
    (actualPalmHomogeneousGeneratorPairGraph ρ hρ hρ1 p hp hpos m n f hn) ((actualPalmDegreeGraph ρ p m).le_topologicalClosure hb) h1)

theorem actualPalmCylinderGraphBoundSkewExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (V W:Finset Site) (f g:GlobalCloudL2) (hf:∀B,¬B⊆V→f B=0) (hg:∀B,¬B⊆W→g B=0):
    (2*(ρ:ℂ))*actualPalmGraphSkewPair (g,actualPalmCylinderGeneratorLp ρ p W g hg) (f,actualPalmCylinderGeneratorLp ρ p V f hf)=
      actualPalmNonStripRaisingPair ρ p f g+((ρ*actualPalmTaggedVelocity p 1:ℝ):ℂ)*actualStripCyclePair ρ hρ.le hρ1.le g f:=by
  have hEq:=actualPalmNonStripRaisingCylinderExact ρ hρ.le hρ1.le p V W f g hf hg
  have hF:actualPalmCylinderLp V f hf=f:=by apply lp.ext;funext B;rfl
  have hG:actualPalmCylinderLp W g hg=g:=by apply lp.ext;funext B;rfl
  have hAdj:=actualPalmCylinderLpAdjoint ρ (actualPalmReflectRate p) W V g f hg hf
  have hP:actualPalmReflectRate (actualPalmReflectRate p)=p:=by funext i;fin_cases i <;> rfl
  rw [hP,hF,hG] at hAdj
  unfold actualPalmGraphSkewPair
  dsimp only
  rw [←hAdj]
  have hInner:inner ℂ g (actualPalmCylinderGeneratorLp ρ p V f hf)-inner ℂ g (actualPalmCylinderGeneratorLp ρ (actualPalmReflectRate p) V f hf)=
    2*actualCylinderCoefficientInner g (fun B=>(actualPalmCylinderGenerator ρ p V f B-actualPalmCylinderReflectedGenerator ρ p V f B)/2):=by
    rw [actualGlobalCloudInnerExact,actualGlobalCloudInnerExact]
    simp_rw [actualCylinderCoefficientInnerFiniteLeft W g _ hg]
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro B hB
    change star (g B)*actualPalmCylinderGenerator ρ p V f B-star (g B)*actualPalmCylinderGenerator ρ (actualPalmReflectRate p) V f B=_
    rw [←actualPalmReflectedGeneratorRate]
    ring
  rw [hInner]
  linear_combination hEq

#print axioms actualPalmHomogeneousGraphCylinderExact
#print axioms actualPalmCylinderGraphBoundSkewExact
end
end ASEPTwoPin
