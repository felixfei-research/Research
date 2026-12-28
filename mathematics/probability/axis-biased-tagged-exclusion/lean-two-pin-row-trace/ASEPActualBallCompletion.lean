import ASEPActualRPCompletionLimit
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem physicalJointSeq_sub (n:ℕ) (f g:Finset Site→ℂ)
    (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2) (A:JointDegreeRep n):
    physicalJointSeq n (fun B=>f B-g B) (actualL2_sub f g hf hg) A=
    physicalJointSeq n f hf A-physicalJointSeq n g hg A:=by
  ext p
  rfl

theorem actualPhysicalBallProjection_sub (n:ℕ) (hn:0<n) (δ:ℝ) (f g:Finset Site→ℂ)
    (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2):
    actualPhysicalBallProjection n hn δ (fun B=>f B-g B) (actualL2_sub f g hf hg)=
    (fun B=>actualPhysicalBallProjection n hn δ f hf B-actualPhysicalBallProjection n hn δ g hg B):=by
  classical
  funext B
  unfold actualPhysicalBallProjection
  split_ifs with h
  · dsimp only
    rw [physicalJointSeq_sub,actualBallProjectionSub]
    rfl
  · simp

theorem actualBall_energyCauchy (n:ℕ) (hn:0<n) (δ:ℝ) (f:ℕ→Finset Site→ℂ)
    (hf:∀ k,Summable fun B=>‖f k B‖^2) (hc:actualEnergyCauchy n f):
    actualEnergyCauchy n (fun k=>actualPhysicalBallProjection n hn δ (f k) (hf k)):=by
  intro ε hε
  obtain ⟨N,hN⟩:=hc ε hε
  refine ⟨N,?_⟩
  intro i hi j hj
  rw [←actualPhysicalBallProjection_sub n hn δ (f i) (f j) (hf i) (hf j)]
  exact (actualPhysicalBallEnergyContraction n hn δ _ _).trans (hN i hi j hj)

theorem actualBall_energyEquivalent (n:ℕ) (hn:0<n) (δ:ℝ) (f g:ℕ→Finset Site→ℂ)
    (hf:∀ k,Summable fun B=>‖f k B‖^2) (hg:∀ k,Summable fun B=>‖g k B‖^2)
    (he:actualEnergyEquivalent n f g):
    actualEnergyEquivalent n (fun k=>actualPhysicalBallProjection n hn δ (f k) (hf k))
      (fun k=>actualPhysicalBallProjection n hn δ (g k) (hg k)):=by
  intro ε hε
  obtain ⟨N,hN⟩:=he ε hε
  refine ⟨N,?_⟩
  intro i hi
  rw [←actualPhysicalBallProjection_sub n hn δ (f i) (g i) (hf i) (hg i)]
  exact (actualPhysicalBallEnergyContraction n hn δ _ _).trans (hN i hi)

#print axioms actualPhysicalBallProjection_sub
#print axioms actualBall_energyCauchy
#print axioms actualBall_energyEquivalent
end
end ASEPTwoPin
