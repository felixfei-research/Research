import ASEPActualPlaquetteEdgeForms
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section
open ASEPPlaquette

def patchPairSet (J:Finset ℕ) (S:Finset (Finset Site)) : Finset Patch :=
  (J.sigma (fun j=>S.image (outside j))).image (fun p=>(p.1,p.2))

theorem patchPair_disjoint (J:Finset ℕ) (S:Finset (Finset Site)) (p:Patch) (hp:p∈patchPairSet J S) : Disjoint p.2 (qVertices p.1) := by
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
  obtain ⟨C,hC,he⟩:=Finset.mem_image.mp (Finset.mem_sigma.mp hq).2
  change Disjoint q.2 (qVertices q.1)
  rw [←he];exact outside_disjoint _ _

theorem patchPair_card (n:ℕ) (J:Finset ℕ) (S:Finset (Finset Site)) (hc:∀ C∈S,C.card=n) (p:Patch) (hp:p∈patchPairSet J S) : p.2.card≤n := by
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
  obtain ⟨C,hC,he⟩:=Finset.mem_image.mp (Finset.mem_sigma.mp hq).2
  change q.2.card≤n
  rw [←he]
  exact (Finset.card_le_card (Finset.sdiff_subset : outside q.1 C⊆C)).trans_eq (hc C hC)

theorem patchUnionForm (n:ℕ) (f g:Finset Site→ℂ) (J:Finset ℕ) (S:Finset (Finset Site))
    (hc:∀ C∈S,C.card=n) (hf:∀ C∉S,f C=0) (hg:∀ C∉S,g C=0) :
    patchSkewSum n f g (patchPairSet J S)=∑ j∈J,∑ i:Fin 4,latticeEdgeSkew f g S (qSite j i) (qSite j (next i)) := by
  unfold patchSkewSum patchPairSet
  have hinj:Function.Injective (fun p:Σ _ : ℕ, Finset Site=>(p.1,p.2)) := by
    intro p q h;rcases p with ⟨j,A⟩;rcases q with ⟨k,B⟩;simp at h;rcases h with ⟨rfl,rfl⟩;rfl
  rw [Finset.sum_image hinj.injOn,Finset.sum_sigma]
  exact Finset.sum_congr rfl (fun j _=>actualPerPlaquetteForm n j S f g hc hf hg)

theorem actualFinitePlaquetteUnionSector (n:ℕ) (f g:Finset Site→ℂ) (J:Finset ℕ) (S:Finset (Finset Site))
    (hc:∀ C∈S,C.card=n) (hf:∀ C∉S,f C=0) (hg:∀ C∉S,g C=0) :
    ENNReal.ofReal (‖∑ j∈J,∑ i:Fin 4,latticeEdgeSkew f g S (qSite j i) (qSite j (next i))‖^2)≤
      (4608:ℝ≥0∞)^2*conveyorRowsEnergy n g*conveyorRowsEnergy n f := by
  rw [←patchUnionForm n f g J S hc hf hg]
  exact actualGlobalPlaquetteSector n f g (patchPairSet J S) (patchPair_disjoint J S) (patchPair_card n J S hc)

#print axioms patchUnionForm
#print axioms actualFinitePlaquetteUnionSector
end
end ASEPTwoPin
