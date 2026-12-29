import ASEPActualPalmWholeSkewBlockRemaining
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualTriDiagonalFiniteSum {R:Type*} [AddCommMonoid R] (m:ℕ) (F:ℕ→ℕ→R)
    (hzero:∀n≤m,F 0 n=0∧F n 0=0)
    (hfar:∀i≤m,∀j≤m,(i+1 < j ∨ j+1 < i)→F i j=0):
    (∑i∈Finset.range (m+1),∑j∈Finset.range (m+1),F i j)=
      (∑i∈Finset.range m,F (i+1) (i+1))+
      (∑i∈Finset.range (m-1), (F (i+2) (i+1)+F (i+1) (i+2))):=by
  induction m with
  | zero => simp [ (hzero 0 (by omega)).1 ]
  | succ m IH =>
    have hrec:=IH (fun n hn=>hzero n (by omega)) (fun i hi j hj h=>hfar i (by omega) j (by omega) h)
    rw [Finset.sum_range_succ (fun i=>∑j∈Finset.range (m+1+1),F i j) (m+1)]
    simp_rw [Finset.sum_range_succ (fun j=>F _ j) (m+1)]
    rw [Finset.sum_add_distrib,hrec]
    have hcol:(∑i∈Finset.range (m+1),F i (m+1))=F m (m+1):=by
      apply Finset.sum_eq_single m
      · intro i hi hne
        exact hfar i (by have :=Finset.mem_range.mp hi;omega) (m+1) (by omega)
          (Or.inl (by have :=Finset.mem_range.mp hi;omega))
      · simp
    have hrow:(∑j∈Finset.range (m+1),F (m+1) j)=F (m+1) m:=by
      apply Finset.sum_eq_single m
      · intro j hj hne
        exact hfar (m+1) (by omega) j (by have :=Finset.mem_range.mp hj;omega)
          (Or.inr (by have :=Finset.mem_range.mp hj;omega))
      · simp
    rw [hcol,hrow,Finset.sum_range_succ (fun i=>F (i+1) (i+1)) m]
    cases m with
    | zero => simp [(hzero 1 (by omega)).1,(hzero 1 (by omega)).2]
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_range_succ (fun i=>F (i+2) (i+1)+F (i+1) (i+2)) m]
      let A:=∑i∈Finset.range (m+1),F (i+1) (i+1)
      let B:=∑i∈Finset.range m,(F (i+2) (i+1)+F (i+1) (i+2))
      have he:(A+B)+F (m+1) (m+2)+(F (m+2) (m+1)+F (m+2) (m+2))=
          (A+F (m+2) (m+2))+(B+(F (m+2) (m+1)+F (m+1) (m+2))):=by abel
      exact he

theorem actualPalmWholeNonStripGraphRemainderExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (a:Site) (g f:GlobalCloudL2×GlobalCloudL2)
    (hg:g∈(actualPalmDegreeGraph ρ p m).topologicalClosure) (hf:f∈(actualPalmDegreeGraph ρ p m).topologicalClosure)
    (hG:actualDegreeAtMost m g.1) (hF:actualDegreeAtMost m f.1):
    let u:=fun n=>actualCloudDegreeLpRestriction f.1 n
    let w:=fun n=>actualCloudDegreeLpRestriction g.1 n
    actualPalmNonStripGraphPair ρ hρ hρ1 p g f=
      (∑i∈Finset.range m,actualPalmSameDegreeNonStripRemainder ρ p (i+1) (u (i+1)) (w (i+1)))+
      (∑i∈Finset.range (m-1),(actualPalmAdjacentNonStripForm ρ p a (i+1) (u (i+1)) (w (i+2))
        -star (actualPalmAdjacentNonStripForm ρ p a (i+1) (w (i+1)) (u (i+2))))) :=by
  intro u w
  let F:=fun i j=>actualPalmNonStripGraphPair ρ hρ hρ1 p
    (actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m i g.1)
    (actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m j f.1)
  have hzero:∀n≤m,F 0 n=0∧F n 0=0:=by
    intro n hn
    exact ⟨(actualPalmNonStripGraphBlockConstant ρ hρ hρ1 p hp hpos m n hn f.1 g.1).1,
      (actualPalmNonStripGraphBlockConstant ρ hρ hρ1 p hp hpos m n hn g.1 f.1).2⟩
  have hfar:∀i≤m,∀j≤m,(i+1 < j ∨ j+1 < i)→F i j=0:=by
    intro i hi j hj h
    exact actualPalmNonStripGraphBlockFar ρ hρ hρ1 p hp hpos m j i hj hi f.1 g.1 h.symm
  have he:=actualPalmNonStripGraphFiniteDegreeSum ρ hρ hρ1 p hp hpos m g f hg hf hG hF
  change actualPalmNonStripGraphPair ρ hρ hρ1 p g f=(∑i∈Finset.range (m+1),∑j∈Finset.range (m+1),F i j) at he
  rw [he,actualTriDiagonalFiniteSum m F hzero hfar]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    exact actualPalmNonStripGraphBlockDiagonal ρ hρ hρ1 p hp hpos m (i+1) (by have :=Finset.mem_range.mp hi;omega) f.1 g.1
  · apply Finset.sum_congr rfl
    intro i hi
    have hn:i+1+1≤m:=by have :=Finset.mem_range.mp hi;omega
    change F (i+1+1) (i+1)+F (i+1) (i+1+1)=_
    unfold F
    rw [actualPalmNonStripGraphBlockRaise ρ hρ hρ1 p hp hpos m (i+1) hn a f.1 g.1,
      actualPalmNonStripGraphBlockLower ρ hρ hρ1 p hp hpos m (i+1) hn a f.1 g.1]
    rfl

#print axioms actualTriDiagonalFiniteSum
#print axioms actualPalmWholeNonStripGraphRemainderExact
end
end ASEPTwoPin
