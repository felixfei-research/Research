import ASEPGenericJ1FiniteKnotWarp
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
def asepThresholdTime (c:ℝ→ℕ)(j:ℕ):ℝ:=sInf {t:ℝ|0≤t ∧ t≤1 ∧ j≤c t}
theorem asepThresholdTimeAttained (c:ℝ→ℕ)(j:ℕ)(hj:j≤c 1)
    (hR:∀t∈Set.Icc (0:ℝ) 1,∃u>t,∀v,t≤v→v<u→c v=c t):
    asepThresholdTime c j∈Set.Icc (0:ℝ) 1 ∧ j≤c (asepThresholdTime c j):=by
  let S: Set ℝ:={t|0≤t ∧ t≤1 ∧ j≤c t}
  have h1:(1:ℝ)∈S:=⟨by norm_num,le_rfl,hj⟩
  have hS:S.Nonempty:=⟨1,h1⟩
  have hb:BddBelow S:=⟨0,fun _ h=>h.1⟩
  have h0:0≤sInf S:=le_csInf hS fun _ h=>h.1
  have hle:sInf S≤1:=csInf_le hb h1
  have ht:sInf S∈Set.Icc (0:ℝ) 1:=⟨h0,hle⟩
  obtain ⟨u,hu,he⟩:=hR (sInf S) ht
  obtain ⟨v,hv,hvu⟩:=exists_lt_of_csInf_lt hS hu
  have hval:=he v (csInf_le hb hv) hvu
  change asepThresholdTime c j∈Set.Icc (0:ℝ) 1 ∧ j≤c (sInf S)
  exact ⟨ht,hval ▸ hv.2.2⟩
theorem asepThresholdTimeCharacter (c:ℝ→ℕ)(hc:Monotone c)(j:ℕ)(hj:j≤c 1)
    (hR:∀t∈Set.Icc (0:ℝ) 1,∃u>t,∀v,t≤v→v<u→c v=c t)
    (t:ASEPBrownianInterval):j≤c t.val↔asepThresholdTime c j≤t.val:=by
  have H:=asepThresholdTimeAttained c j hj hR
  constructor
  · intro ht
    exact csInf_le ⟨0,fun _ h=>h.1⟩ (show t.val∈{v:ℝ|0≤v ∧ v≤1 ∧ j≤c v} from ⟨t.property.1,t.property.2,ht⟩)
  · intro ht
    exact H.2.trans (hc ht)
theorem asepFiniteMonotoneThresholdDetermines {I:Type*}(c:I→ℝ→ℕ)(hc:∀i,Monotone (c i))
    (hR:∀i,∀t∈Set.Icc (0:ℝ) 1,∃u>t,∀v,t≤v→v<u→c i v=c i t)
    (x y:ASEPBrownianInterval)
    (H:∀i j,j≤c i 1→(asepThresholdTime (c i) j≤x.val↔asepThresholdTime (c i) j≤y.val)):
    ∀i,c i x.val=c i y.val:=by
  intro i
  apply le_antisymm
  · have hj:c i x.val≤c i 1:=hc i x.property.2
    exact (asepThresholdTimeCharacter (c i) (hc i) _ hj (hR i) y).2
      ((H i _ hj).1 ((asepThresholdTimeCharacter (c i) (hc i) _ hj (hR i) x).1 le_rfl))
  · have hj:c i y.val≤c i 1:=hc i y.property.2
    exact (asepThresholdTimeCharacter (c i) (hc i) _ hj (hR i) x).2
      ((H i _ hj).2 ((asepThresholdTimeCharacter (c i) (hc i) _ hj (hR i) y).1 le_rfl))
#print axioms asepThresholdTimeAttained
#print axioms asepThresholdTimeCharacter
#print axioms asepFiniteMonotoneThresholdDetermines
end
end ASEPTwoPin
