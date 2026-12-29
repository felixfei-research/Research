import ASEPActualPalmUniformAdjacentTestBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4500000

def actualPalmShiftGradeTestPair (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (n:ℕ) (u:GlobalCloudL2):GlobalCloudL2×GlobalCloudL2:=
  let w:=actualPalmTotalShiftLaplacian (actualCloudDegreeLpRestriction u n)
  (w,actualPalmFiniteDegreeGeneratorChoice ρ hρ hρ1 p hp hpos n w
    (fun B h=>actualPalmTotalShiftLaplacianHomogeneous n _ (actualCloudDegreeLpHomogeneous _ _) B (by omega)))

theorem actualPalmShiftGradeTestPairGraph (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (n:ℕ) (u:GlobalCloudL2):
    actualPalmShiftGradeTestPair ρ hρ hρ1 p hp hpos n u∈(actualPalmCylinderGraph ρ p).topologicalClosure:=
  actualPalmDegreeGraphClosedSubset ρ p n (actualPalmFiniteDegreeGeneratorChoiceGraph _ _ _ _ _ _ _ _ _)

theorem actualPalmUniformHomogeneousNonStripTest (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (f:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure) (m:ℕ→ℕ) (hf:∀j,actualDegreeAtMost (m j) (f j).1.1)
    (hB:∀n:ℕ,0<n→∃B:ℝ≥0∞,B≠⊤∧∀j,actualPalmGradeSeminormSq ρ (actualPalmTaggedVelocity p) n (actualCloudDegreeLpRestriction (f j).1.1 n)≤B)
    (n:ℕ) (hn:0<n):
    ActualPalmUniformTestBound n (fun j u=>actualPalmNonStripGraphPair ρ hρ hρ1 p (actualPalmShiftGradeTestPair ρ hρ hρ1 p hp hpos n u) (f j).1):=by
  let v:=actualPalmTaggedVelocity p
  let F:=fun j k=>actualCloudDegreeLpRestriction (f j).1.1 k
  let S:=actualPalmTotalShiftLaplacian
  let D:=fun j u=>actualPalmSameDegreeNonStripRemainder ρ p n (F j n) (S u)
  let L:=fun j u=>if n=1 then 0 else actualPalmAdjacentNonStripForm ρ p (0,0) (n-1) (F j (n-1)) (S u)
  let U:=fun j u=>actualPalmAdjacentNonStripForm ρ p (0,0) n (S u) (F j (n+1))
  have hD:ActualPalmUniformTestBound n D:=by
    obtain ⟨B,hB,hF⟩:=hB n hn
    have he:n-1+1=n:=by omega
    have h:=actualPalmGradePairSameDegree ρ hρ hρ1 p (n-1)
    rw [he] at h
    exact actualPalmUniformGradeTestRight ρ v n n _ h (fun j=>F j n) (fun j=>actualCloudDegreeLpHomogeneous _ _) B hB hF
  have hL:ActualPalmUniformTestBound n L:=by
    by_cases h:n=1
    · exact ⟨0,by norm_num,fun j u hu=>by simp [L,h]⟩
    · obtain ⟨B,hB,hF⟩:=hB (n-1) (by omega)
      have e1:n-2+1=n-1:=by omega
      have e2:n-2+2=n:=by omega
      have H:=actualPalmUniformAdjacentTestRight ρ p (n-2) (fun j=>F j (n-1))
      simp only [e1,e2] at H
      simpa [L,h,F,S] using H (fun j=>actualCloudDegreeLpHomogeneous _ _) B hB hF
  have hU:ActualPalmUniformTestBound n U:=by
    obtain ⟨B,hB,hF⟩:=hB (n+1) (by omega)
    have e1:n-1+1=n:=by omega
    have e2:n-1+2=n+1:=by omega
    have H:=actualPalmUniformAdjacentTestLeft ρ p (n-1) (fun j=>F j (n+1))
    simp only [e1,e2] at H
    exact H (fun j=>actualCloudDegreeLpHomogeneous _ _) B hB hF
  apply actualPalmUniformTestBoundOfEq _ _ _ _ (actualPalmUniformTestBoundSub _ _ _ (actualPalmUniformTestBoundAdd _ _ _ hD hL) (actualPalmUniformTestBoundConj _ _ hU))
  intro j u hu
  let a:=actualPalmShiftGradeTestPair ρ hρ hρ1 p hp hpos n u
  have ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure:=actualPalmShiftGradeTestPairGraph _ _ _ _ _ _ _ _
  have hA:a.1=S u:=by change S (actualCloudDegreeLpRestriction u n)=S u;rw [actualCloudDegreeRestrictionSelf n u hu]
  let M:=max (m j) (n+1)
  have hhm:actualDegreeAtMost M (f j).1.1:=fun B h=>hf j B (by unfold M at h;omega)
  have haH:∀B,B.card≠n→a.1 B=0:=by rw [hA];exact actualPalmTotalShiftLaplacianHomogeneous _ _ hu
  have haM:actualDegreeAtMost M a.1:=fun B h=>haH B (by unfold M at h;omega)
  have hEq:=actualPalmNonStripHomogeneousTestRowExact ρ hρ hρ1 p hp hpos M n hn (le_max_right _ _) a (f j).1
    (actualPalmClosedGraphFiniteDegree ρ hρ hρ1 p hp hpos M a ha haM) (actualPalmClosedGraphFiniteDegree ρ hρ hρ1 p hp hpos M (f j).1 (f j).2 hhm) haH hhm
  change actualPalmNonStripGraphPair ρ hρ hρ1 p a (f j).1=D j u+L j u-star (U j u)
  rw [hEq,hA]

#print axioms actualPalmShiftGradeTestPairGraph
#print axioms actualPalmUniformHomogeneousNonStripTest
end
end ASEPTwoPin
