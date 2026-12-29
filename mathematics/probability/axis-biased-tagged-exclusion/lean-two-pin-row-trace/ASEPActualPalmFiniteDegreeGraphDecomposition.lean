import ASEPActualPalmStripCycleFiniteDegreeContinuous
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualCloudDegreeLpFiniteSum (m:ℕ) (f:GlobalCloudL2) (hf:actualDegreeAtMost m f):
    (∑n∈Finset.range (m+1),actualCloudDegreeLpRestriction f n)=f:=by
  apply lp.ext
  funext B
  have h:(∑n∈Finset.range (m+1),actualCloudDegreeLpRestriction f n:GlobalCloudL2) B=
      ∑n∈Finset.range (m+1),actualCloudDegreeLpRestriction f n B:=by
    change actualPalmL2CoeffEval B (∑n∈Finset.range (m+1),actualCloudDegreeLpRestriction f n)=_
    rw [map_sum];rfl
  rw [h]
  by_cases hB:B.card≤m
  · rw [Finset.sum_eq_single B.card]
    · change actualCloudDegreeRestriction f B.card B=f B
      simp [actualCloudDegreeRestriction]
    · intro n hn hne
      exact actualCloudDegreeLpHomogeneous f n B (Ne.symm hne)
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))
  · rw [hf B (by omega)]
    exact Finset.sum_eq_zero (fun n hn=>actualCloudDegreeLpHomogeneous f n B (by have :=Finset.mem_range.mp hn;omega))

def actualPalmHomogeneousGeneratorPair (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m n:ℕ) (f:GlobalCloudL2)
    (hn:n≤m):GlobalCloudL2×GlobalCloudL2:=
  let K:=actualPalmDegreeAtMostSubmodule m
  let hK:∀x:K,actualDegreeAtMost m x.1:=fun x=>(actualPalmDegreeAtMostSubmoduleMem m x.1).mp x.2
  let u:K:=⟨actualCloudDegreeLpRestriction f n,(actualPalmDegreeAtMostSubmoduleMem m _).mpr
    (fun B hB=>actualCloudDegreeLpHomogeneous f n B (by omega))⟩
  (u.1,actualPalmFiniteDegreeGeneratorCLM ρ hρ hρ1 p hp hpos m K hK u)

theorem actualPalmHomogeneousGeneratorPairGraph (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m n:ℕ) (f:GlobalCloudL2) (hn:n≤m):
    actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n f hn∈(actualPalmDegreeGraph ρ p m).topologicalClosure:=by
  apply actualPalmFiniteDegreeGeneratorCLMGraph

theorem actualPalmGraphDegreeSum (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmDegreeGraph ρ p m).topologicalClosure) (hA:actualDegreeAtMost m a.1):
    (∑n∈(Finset.range (m+1)).attach,actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n.val a.1
      (by have :=Finset.mem_range.mp n.property;omega))=a:=by
  let b:=∑n∈(Finset.range (m+1)).attach,actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n.val a.1
      (by have :=Finset.mem_range.mp n.property;omega)
  have hb:b∈(actualPalmDegreeGraph ρ p m).topologicalClosure:=Submodule.sum_mem _
    (fun n _=>actualPalmHomogeneousGeneratorPairGraph ρ hρ hρ1 p hp hpos m n.val a.1 _)
  have h1:b.1=a.1:=by
    unfold b
    change (ContinuousLinearMap.fst ℂ GlobalCloudL2 GlobalCloudL2) (∑n∈(Finset.range (m+1)).attach,
      actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n.val a.1 _)=_
    rw [map_sum]
    change (∑n∈(Finset.range (m+1)).attach,actualCloudDegreeLpRestriction a.1 n.val)=_
    rw [Finset.sum_attach]
    exact actualCloudDegreeLpFiniteSum m a.1 hA
  exact Prod.ext h1 (actualPalmDegreeGraphSecondUnique ρ hρ hρ1 p hp hpos m b a hb ha h1)

def actualPalmGraphSkewPair (a f:GlobalCloudL2×GlobalCloudL2):ℂ:=
  (inner ℂ a.1 f.2-inner ℂ a.2 f.1)/2

theorem actualPalmGraphSkewPairSum (D C:Finset ℕ) (a f:ℕ→GlobalCloudL2×GlobalCloudL2):
    actualPalmGraphSkewPair (∑i∈D,a i) (∑j∈C,f j)=∑i∈D,∑j∈C,actualPalmGraphSkewPair (a i) (f j):=by
  unfold actualPalmGraphSkewPair
  change (inner ℂ ((ContinuousLinearMap.fst ℂ GlobalCloudL2 GlobalCloudL2) (∑i∈D,a i))
    ((ContinuousLinearMap.snd ℂ GlobalCloudL2 GlobalCloudL2) (∑j∈C,f j))-
    inner ℂ ((ContinuousLinearMap.snd ℂ GlobalCloudL2 GlobalCloudL2) (∑i∈D,a i))
    ((ContinuousLinearMap.fst ℂ GlobalCloudL2 GlobalCloudL2) (∑j∈C,f j)))/2=_
  simp_rw [map_sum,sum_inner,inner_sum]
  rw [←Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Finset.sum_sub_distrib,Finset.sum_div]
  rfl

theorem actualPalmGraphSkewPairConj (a f:GlobalCloudL2×GlobalCloudL2):
    actualPalmGraphSkewPair a f= -star (actualPalmGraphSkewPair f a):=by
  unfold actualPalmGraphSkewPair
  have h1:star (inner ℂ f.1 a.2)=inner ℂ a.2 f.1:=inner_conj_symm _ _
  have h2:star (inner ℂ f.2 a.1)=inner ℂ a.1 f.2:=inner_conj_symm _ _
  change _= -(starRingEnd ℂ) ((inner ℂ f.1 a.2-inner ℂ f.2 a.1)/2)
  rw [map_div₀,map_sub]
  change _= -((star (inner ℂ f.1 a.2)-star (inner ℂ f.2 a.1))/(starRingEnd ℂ) 2)
  rw [h1,h2]
  rw [map_ofNat]
  ring

#print axioms actualCloudDegreeLpFiniteSum
#print axioms actualPalmHomogeneousGeneratorPairGraph
#print axioms actualPalmGraphDegreeSum
#print axioms actualPalmGraphSkewPairSum
#print axioms actualPalmGraphSkewPairConj
end
end ASEPTwoPin
