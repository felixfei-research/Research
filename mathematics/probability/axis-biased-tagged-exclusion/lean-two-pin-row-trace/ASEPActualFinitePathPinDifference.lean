import ASEPActualPinDifferenceLowComposition
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualLatticeNeighborConnected (a b:Site):Relation.ReflTransGen neighbor a b:=by
  rcases a with ⟨x,y⟩
  rcases b with ⟨z,w⟩
  have hH(t:ℤ):Relation.ReflTransGen neighbor (x,y) (x+t,y):=by
    induction t using Int.induction_on with
    | zero=>simp only [add_zero];exact Relation.ReflTransGen.refl
    | succ i hi=>
      apply hi.tail
      unfold neighbor
      right
      constructor
      · rfl
      · change |(x+(i:ℤ))-(x+((i:ℤ)+1))|=1
        rw [show (x+(i:ℤ))-(x+((i:ℤ)+1))= -1 by ring];norm_num
    | pred i hi=>
      apply hi.tail
      unfold neighbor
      right
      constructor
      · rfl
      · change |(x+ -(i:ℤ))-(x+(-(i:ℤ)-1))|=1
        rw [show (x+ -(i:ℤ))-(x+(-(i:ℤ)-1))=1 by ring];norm_num
  have hV(t:ℤ):Relation.ReflTransGen neighbor (z,y) (z,y+t):=by
    induction t using Int.induction_on with
    | zero=>simp only [add_zero];exact Relation.ReflTransGen.refl
    | succ i hi=>
      apply hi.tail
      unfold neighbor
      left
      constructor
      · rfl
      · change |(y+(i:ℤ))-(y+((i:ℤ)+1))|=1
        rw [show (y+(i:ℤ))-(y+((i:ℤ)+1))= -1 by ring];norm_num
    | pred i hi=>
      apply hi.tail
      unfold neighbor
      left
      constructor
      · rfl
      · change |(y+ -(i:ℤ))-(y+(-(i:ℤ)-1))|=1
        rw [show (y+ -(i:ℤ))-(y+(-(i:ℤ)-1))=1 by ring];norm_num
  have h1:Relation.ReflTransGen neighbor (x,y) (z,y):=by simpa using hH (z-x)
  have h2:Relation.ReflTransGen neighbor (z,y) (z,w):=by simpa using hV (w-y)
  exact h1.trans h2

theorem pinDifference_chain (a b c:Site) (g:Finset Site→ℂ):
    pinDifference a c g=(fun B=>pinDifference a b g B-pinDifference c b g B):=by
  funext B
  unfold pinDifference
  ring

theorem actualLowParentPinDifference_path (a b:Site):
    ∃ C:ℕ,∀ (m:ℕ) (hm:0<m) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1)
      (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hcard:∀ B,B.card≠m+1→g B=0),
    homogeneousSqMass m (actualPhysicalBallProjection m hm δ (pinDifference a b g) (pinDifference_l2 a b g hg))≤
      (C:ℝ≥0∞)*((2+96*(m:ℝ≥0∞)^2*ENNReal.ofReal (δ^2))*complexExchangeEnergy (m+1) g):=by
  have h:=actualLatticeNeighborConnected a b
  induction h with
  | refl=>
    refine ⟨0,fun m hm δ hδ hδ1 g hg hcard=>?_⟩
    have hproj:actualPhysicalBallProjection m hm δ (pinDifference a a g) (pinDifference_l2 a a g hg)=
      fun B=>actualPhysicalBallProjection m hm δ (pinSlice a g) (pinSlice_l2 g a hg) B-
        actualPhysicalBallProjection m hm δ (pinSlice a g) (pinSlice_l2 g a hg) B:=
      actualPhysicalBallProjection_sub m hm δ _ _ (pinSlice_l2 g a hg) (pinSlice_l2 g a hg)
    rw [hproj];simp [homogeneousSqMass]
  | @tail b c hab hbc ih=>
    obtain ⟨C,hC⟩:=ih
    refine ⟨2*(C+1),fun m hm δ hδ hδ1 g hg hcard=>?_⟩
    have hp:=actualPhysicalBallProjection_sub m hm δ (pinDifference a b g) (pinDifference c b g)
      (pinDifference_l2 a b g hg) (pinDifference_l2 c b g hg)
    have he:actualPhysicalBallProjection m hm δ (pinDifference a c g) (pinDifference_l2 a c g hg)=
      fun B=>actualPhysicalBallProjection m hm δ (pinDifference a b g) (pinDifference_l2 a b g hg) B-
        actualPhysicalBallProjection m hm δ (pinDifference c b g) (pinDifference_l2 c b g hg) B:=by
      rw [←hp]
      have hh:=pinDifference_chain a b c g
      congr 1
    rw [he]
    apply (homogeneousSqMass_sub _ _ _).trans
    have hA:=hC m hm δ hδ hδ1 g hg hcard
    have hB:=actualLowParentPinDifference m hm δ hδ hδ1 c b ((neighbor_symm _ _).mp hbc) g hg hcard
    apply le_trans (mul_le_mul_left' (add_le_add hA hB) _)
    push_cast
    ring_nf
    exact le_refl (_:ℝ≥0∞)

theorem actualLowChildPinDifference_path (a b:Site):
    ∃ C:ℕ,∀ (m:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1)
      (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy (m+2) g≠⊤),
    homogeneousSqMass (m+1) (pinDifference a b (actualPhysicalBallProjection (m+2) (by omega) δ g hg))≤
      (C:ℝ≥0∞)*(2*(volume (actualMomentumBall δ)*complexExchangeEnergy (m+2) g)+8*
        (((m+1:ℕ):ℝ≥0∞)*((m+2:ℕ):ℝ≥0∞)*ENNReal.ofReal (15*δ*Real.log (2+((m+2:ℕ):ℝ)/δ))*
          ((36000*((m+2:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+2) g))):=by
  have h:=actualLatticeNeighborConnected a b
  induction h with
  | refl=>
    refine ⟨0,fun m δ hδ hδ1 g hg hE=>?_⟩
    simp [pinDifference,homogeneousSqMass]
  | @tail b c hab hbc ih=>
    obtain ⟨C,hC⟩:=ih
    refine ⟨2*(C+1),fun m δ hδ hδ1 g hg hE=>?_⟩
    rw [pinDifference_chain a b c]
    apply (homogeneousSqMass_sub _ _ _).trans
    have hA:=hC m δ hδ hδ1 g hg hE
    have hB:=actualLowChildPinDifference m δ hδ hδ1 c b ((neighbor_symm _ _).mp hbc) g hg hE
    apply le_trans (mul_le_mul_left' (add_le_add hA hB) _)
    push_cast
    ring_nf
    exact le_refl (_:ℝ≥0∞)

#print axioms actualLatticeNeighborConnected
#print axioms actualLowParentPinDifference_path
#print axioms actualLowChildPinDifference_path
end
end ASEPTwoPin
