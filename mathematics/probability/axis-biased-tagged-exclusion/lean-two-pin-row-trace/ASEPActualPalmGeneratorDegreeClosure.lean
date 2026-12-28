import ASEPActualPalmGeneratorDegree
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmBulkSiteOperatorDegreeBound (ρ:ℝ) (z:Site) (hz:z≠0) (x:Site) (m:ℕ)
    (g:Finset Site→ℂ) (h:actualDegreeAtMost m g):
    actualDegreeAtMost (m+1) (actualPalmBulkSiteOperator ρ z x g):=by
  unfold actualPalmBulkSiteOperator
  split_ifs with hz'
  · intro B _;rfl
  · have hx:x≠0:=fun he=>hz' (Or.inl he)
    have hy:x+z≠0:=fun he=>hz' (Or.inr (eq_neg_of_add_eq_zero_left he))
    have hab:squeezeSite x≠squeezeSite (x+z):=by
      intro he
      have he':x=x+z:=by simpa [unSqueeze_squeeze x hx,unSqueeze_squeeze (x+z) hy] using congrArg unSqueezeSite he
      exact hz (add_left_cancel (show x+z=x+0 by simpa using he'.symm))
    exact actualBulkDirectedMarkDegreeBound ρ _ _ hab m g h

theorem actualPalmDirectionGeneratorDegreeBound (ρ:ℝ) (V:Finset Site) (j:TaggedShiftKind) (m:ℕ)
    (g:Finset Site→ℂ) (h:actualDegreeAtMost m g):
    actualDegreeAtMost (m+1) (actualPalmDirectionGenerator ρ V j g):=by
  intro B hB
  unfold actualPalmDirectionGenerator
  simp_rw [actualPalmBulkSiteOperatorDegreeBound ρ _ (actualPalmDirection_nonzero j) _ m g h B hB,
    actualPalmTaggedMarkDegreeBound ρ j m g h B hB]
  simp

theorem actualPalmCylinderGeneratorDegreeBound (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (m:ℕ)
    (g:Finset Site→ℂ) (h:actualDegreeAtMost m g):
    actualDegreeAtMost (m+1) (actualPalmCylinderGenerator ρ p V g):=by
  intro B hB
  unfold actualPalmCylinderGenerator
  simp_rw [actualPalmDirectionGeneratorDegreeBound ρ V _ m g h B hB]
  simp

theorem actualPalmReflectedGeneratorDegreeBound (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (m:ℕ)
    (g:Finset Site→ℂ) (h:actualDegreeAtMost m g):
    actualDegreeAtMost (m+1) (actualPalmCylinderReflectedGenerator ρ p V g):=by
  intro B hB
  unfold actualPalmCylinderReflectedGenerator
  simp_rw [actualPalmDirectionGeneratorDegreeBound ρ V _ m g h B hB]
  simp

def actualPalmCylinderIterate (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ):ℕ→Finset Site×(Finset Site→ℂ)
  | 0=>(V,g)
  | k+1=>let h:=actualPalmCylinderIterate ρ p V g k
         (actualPalmCylinderSupport h.1,actualPalmCylinderGenerator ρ p h.1 h.2)

theorem actualPalmCylinderIterateSupportDegree (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (m:ℕ) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (h:actualDegreeAtMost m g) (k:ℕ):
    let u:=actualPalmCylinderIterate ρ p V g k
    (∀B,¬B⊆u.1→u.2 B=0) ∧ actualDegreeAtMost (m+k) u.2:=by
  induction k with
  | zero=>exact ⟨hG,h⟩
  | succ k ih=>
      let u:=actualPalmCylinderIterate ρ p V g k
      change (∀B,¬B⊆u.1→u.2 B=0) ∧ actualDegreeAtMost (m+k) u.2 at ih
      change (∀B,¬B⊆actualPalmCylinderSupport u.1→actualPalmCylinderGenerator ρ p u.1 u.2 B=0)∧
        actualDegreeAtMost (m+(k+1)) (actualPalmCylinderGenerator ρ p u.1 u.2)
      rw [←Nat.add_assoc]
      exact ⟨actualPalmCylinderGeneratorSupport ρ p u.1 u.2 ih.1,actualPalmCylinderGeneratorDegreeBound ρ p u.1 _ u.2 ih.2⟩

#print axioms actualPalmCylinderGeneratorDegreeBound
#print axioms actualPalmReflectedGeneratorDegreeBound
#print axioms actualPalmCylinderIterateSupportDegree
end
end ASEPTwoPin
