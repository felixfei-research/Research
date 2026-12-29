import ASEPActualPalmStripCycleFiniteDegreeSum
import ASEPActualPalmAdjacentSkewRemainderGlobal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualPalmGraphDegreePiece (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m n:ℕ) (f:GlobalCloudL2):GlobalCloudL2×GlobalCloudL2:=
  if hn:n≤m then actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n f hn else 0

theorem actualPalmGraphDegreePieceFirst (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m n:ℕ) (f:GlobalCloudL2) (hn:n≤m):
    (actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m n f).1=actualCloudDegreeLpRestriction f n:=by
  simp [actualPalmGraphDegreePiece,hn,actualPalmHomogeneousGeneratorPair]

theorem actualPalmGraphDegreePieceSum (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (f:GlobalCloudL2×GlobalCloudL2)
    (hf:f∈(actualPalmDegreeGraph ρ p m).topologicalClosure) (hF:actualDegreeAtMost m f.1):
    (∑n∈Finset.range (m+1),actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m n f.1)=f:=by
  conv_rhs => rw [←actualPalmGraphDegreeSum ρ hρ hρ1 p hp hpos m f hf hF]
  conv_lhs => rw [←Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro n hn
  simp [actualPalmGraphDegreePiece,show n.val≤m by have :=Finset.mem_range.mp n.property;omega]

def actualPalmNonStripGraphPair (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (g f:GlobalCloudL2×GlobalCloudL2):ℂ:=
  actualPalmGraphSkewPair g f-inner ℂ g.1 (actualPalmMergedDriftCLM ρ (actualPalmTaggedVelocity p) f.1)
    -((actualPalmTaggedVelocity p 1:ℝ):ℂ)/2*actualStripCyclePair ρ hρ.le hρ1.le g.1 f.1

theorem actualPalmNonStripGraphPairSum (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (m:ℕ)
    (D C:Finset ℕ) (g f:ℕ→GlobalCloudL2×GlobalCloudL2)
    (hG:∀i∈D,actualDegreeAtMost m (g i).1) (hF:∀j∈C,actualDegreeAtMost m (f j).1):
    actualPalmNonStripGraphPair ρ hρ hρ1 p (∑i∈D,g i) (∑j∈C,f j)=
    ∑i∈D,∑j∈C,actualPalmNonStripGraphPair ρ hρ hρ1 p (g i) (f j):=by
  unfold actualPalmNonStripGraphPair
  rw [actualPalmGraphSkewPairSum]
  have hg:(∑i∈D,g i).1=(∑i∈D,(g i).1:GlobalCloudL2):=by
    change (ContinuousLinearMap.fst ℂ GlobalCloudL2 GlobalCloudL2) (∑i∈D,g i)=_
    rw [map_sum];rfl
  have hf:(∑j∈C,f j).1=(∑j∈C,(f j).1:GlobalCloudL2):=by
    change (ContinuousLinearMap.fst ℂ GlobalCloudL2 GlobalCloudL2) (∑j∈C,f j)=_
    rw [map_sum];rfl
  rw [hg,hf,map_sum,sum_inner]
  simp_rw [inner_sum]
  rw [actualStripCyclePairFiniteDegreeSumLeft ρ hρ.le hρ1.le m m D (fun i=>(g i).1) _ hG
    (actualDegreeAtMostSum m C (fun j=>(f j).1) hF)]
  have hS:(∑i∈D,actualStripCyclePair ρ hρ.le hρ1.le (g i).1 (∑j∈C,(f j).1))=
      ∑i∈D,∑j∈C,actualStripCyclePair ρ hρ.le hρ1.le (g i).1 (f j).1:=by
    apply Finset.sum_congr rfl
    intro i hi
    exact actualStripCyclePairFiniteDegreeSumRight ρ hρ.le hρ1.le m m C (fun j=>(f j).1) (g i).1 hF (hG i hi)
  rw [hS]
  simp_rw [Finset.mul_sum]
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]

theorem actualPalmNonStripGraphFiniteDegreeSum (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (g f:GlobalCloudL2×GlobalCloudL2)
    (hg:g∈(actualPalmDegreeGraph ρ p m).topologicalClosure) (hf:f∈(actualPalmDegreeGraph ρ p m).topologicalClosure)
    (hG:actualDegreeAtMost m g.1) (hF:actualDegreeAtMost m f.1):
    actualPalmNonStripGraphPair ρ hρ hρ1 p g f=∑i∈Finset.range (m+1),∑j∈Finset.range (m+1),
    actualPalmNonStripGraphPair ρ hρ hρ1 p (actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m i g.1)
      (actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m j f.1):=by
  conv_lhs =>
    rw [←actualPalmGraphDegreePieceSum ρ hρ hρ1 p hp hpos m g hg hG,
      ←actualPalmGraphDegreePieceSum ρ hρ hρ1 p hp hpos m f hf hF]
  apply actualPalmNonStripGraphPairSum ρ hρ hρ1 p m _ _
  all_goals
    intro i hi B hB
    have h:i≤m:=by have :=Finset.mem_range.mp hi;omega
    rw [actualPalmGraphDegreePieceFirst _ _ _ _ _ _ _ _ _ h]
    exact actualCloudDegreeLpHomogeneous _ _ B (by omega)

#print axioms actualPalmGraphDegreePieceFirst
#print axioms actualPalmGraphDegreePieceSum
#print axioms actualPalmNonStripGraphPairSum
#print axioms actualPalmNonStripGraphFiniteDegreeSum
end
end ASEPTwoPin
