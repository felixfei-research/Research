import ASEPActualPalmFiniteDegreeGraphDecomposition
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmDegreeGraphMono (ρ:ℝ) (p:Fin 4→ℝ) {n m:ℕ} (hn:n≤m):
    (actualPalmDegreeGraph ρ p n).topologicalClosure≤(actualPalmDegreeGraph ρ p m).topologicalClosure:=by
  apply Submodule.topologicalClosure_minimal
  · intro a ha
    exact (actualPalmDegreeGraph ρ p m).le_topologicalClosure ⟨ha.1,fun B hB=>ha.2 B (by omega)⟩
  · exact Submodule.isClosed_topologicalClosure _

theorem actualPalmHomogeneousGraphOutputDegree (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m n:ℕ) (f:GlobalCloudL2) (hn:n≤m):
    actualDegreeAtMost (n+1) (actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n f hn).2:=by
  let a:=actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n f hn
  let b:=actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos n n f le_rfl
  have ha:=actualPalmHomogeneousGeneratorPairGraph ρ hρ hρ1 p hp hpos m n f hn
  have hb:=actualPalmHomogeneousGeneratorPairGraph ρ hρ hρ1 p hp hpos n n f le_rfl
  have h:=actualPalmDegreeGraphSecondUnique ρ hρ hρ1 p hp hpos m a b ha (actualPalmDegreeGraphMono ρ p hn hb) rfl
  change actualDegreeAtMost (n+1) a.2
  rw [h]
  exact actualPalmDegreeGraphOutputDegree ρ hρ hρ1 p hp hpos n b hb

theorem actualHomogeneousInnerLowerDegreeZero (n m:ℕ) (hn:m<n) (f g:GlobalCloudL2)
    (hf:∀B,B.card≠n→f B=0) (hg:actualDegreeAtMost m g):
    inner ℂ f g=0:=by
  rw [lp.inner_eq_tsum]
  have h:∀B:Finset Site,inner ℂ (f B) (g B)=0:=by
    intro B
    by_cases hB:B.card=n
    · rw [hg B (by omega),inner_zero_right]
    · rw [hf B hB,inner_zero_left]
  simp_rw [h,tsum_zero]

theorem actualPalmHomogeneousSkewFarZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m n k:ℕ) (f g:GlobalCloudL2) (hn:n≤m) (hk:k≤m)
    (hfar:n+1<k∨k+1<n):
    actualPalmGraphSkewPair
      (actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m k g hk)
      (actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n f hn)=0:=by
  let a:=actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m k g hk
  let b:=actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n f hn
  change actualPalmGraphSkewPair a b=0
  have ha:∀B,B.card≠k→a.1 B=0:=actualCloudDegreeLpHomogeneous g k
  have hb:∀B,B.card≠n→b.1 B=0:=actualCloudDegreeLpHomogeneous f n
  -- Far-off-diagonal for each separate generator, using the reflected generator when the tested degree is lower.
  have hL:∀(q r:ℕ)(hq:q≤m)(hr:r≤m)(u w:GlobalCloudL2),q+1<r→
      inner ℂ (actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m r w hr).1
        (actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m q u hq).2=0:=by
    intro q r hq hr u w hqr
    exact actualHomogeneousInnerLowerDegreeZero r (q+1) hqr _ _ (actualCloudDegreeLpHomogeneous w r)
      (actualPalmHomogeneousGraphOutputDegree ρ hρ hρ1 p hp hpos m q u hq)
  have hR:∀(q r:ℕ)(hq:q≤m)(hr:r≤m)(u w:GlobalCloudL2),q+1<r→
      inner ℂ (actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m q u hq).1
        (actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m r w hr).2=0:=by
    intro q r hq hr u w hqr
    let P:=actualPalmReflectRate p
    have hp':∀i,0≤P i:=actualPalmReflectRateNonneg p hp
    have hpos':0<∑i:Fin 4,P i:=by unfold P;rw [Fin.sum_univ_four] at hpos ⊢;change 0<p 1+p 0+p 3+p 2;linarith
    let a':=actualPalmHomogeneousGeneratorPair ρ hρ hρ1 P hp' hpos' m q u hq
    let b':=actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m r w hr
    change inner ℂ a'.1 b'.2=0
    rw [actualPalmClosedCylinderGraphAdjointPair ρ p a' b'
      (actualPalmDegreeGraphClosedSubset ρ P m (actualPalmHomogeneousGeneratorPairGraph ρ hρ hρ1 P hp' hpos' m q u hq))
      (actualPalmDegreeGraphClosedSubset ρ p m (actualPalmHomogeneousGeneratorPairGraph ρ hρ hρ1 p hp hpos m r w hr)),
      ←inner_conj_symm]
    have he:inner ℂ b'.1 a'.2=0:=actualHomogeneousInnerLowerDegreeZero r (q+1) hqr _ _ (actualCloudDegreeLpHomogeneous w r)
      (actualPalmHomogeneousGraphOutputDegree ρ hρ hρ1 P hp' hpos' m q u hq)
    rw [he]
    simp
  unfold actualPalmGraphSkewPair
  rcases hfar with hfar|hfar
  · rw [show inner ℂ a.1 b.2=0 from hL n k hn hk f g hfar,←inner_conj_symm]
    rw [show inner ℂ b.1 a.2=0 from hR n k hn hk f g hfar]
    simp
  · rw [show inner ℂ a.1 b.2=0 from hR k n hk hn g f hfar,←inner_conj_symm]
    rw [show inner ℂ b.1 a.2=0 from hL k n hk hn g f hfar]
    simp

#print axioms actualPalmDegreeGraphMono
#print axioms actualPalmHomogeneousGraphOutputDegree
#print axioms actualHomogeneousInnerLowerDegreeZero
#print axioms actualPalmHomogeneousSkewFarZero
end
end ASEPTwoPin
