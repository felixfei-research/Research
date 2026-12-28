import ASEPActualPalmPhysicalBulkFiniteEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmPhysicalBulkTerm (p:Fin 4→ℝ) (g:Finset Site→ℂ) (i:Fin 4) (x:Site) (B:Finset Site):ℝ≥0∞:=
  if x=0 ∨ x+actualPalmDirection (actualNearestTagKind i)=0 then 0 else
    ENNReal.ofReal (p i*‖g (swapSet (squeezeSite x) (squeezeSite (x+actualPalmDirection (actualNearestTagKind i))) B)-g B‖^2)

theorem actualPalmPhysicalBulkFiniteRectangle (p:Fin 4→ℝ) (hp:∀i,0≤p i) (g:Finset Site→ℂ)
    (T:Finset Site) (U:Finset (Finset Site)):
    (∑i:Fin 4,∑x∈T,∑B∈U,actualPalmPhysicalBulkTerm p g i x B)=
      ENNReal.ofReal (actualPalmPhysicalBulkFiniteEnergy p g (fun _=>T) (fun _ _=>U)):=by
  unfold actualPalmPhysicalBulkFiniteEnergy
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl;intro i _
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl;intro x _
      unfold actualPalmPhysicalBulkTerm
      split_ifs
      · simp
      · rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg]
        intro B _;exact mul_nonneg (hp i) (sq_nonneg _)
    · intro x _
      split_ifs
      · simp
      · exact mul_nonneg (hp i) (Finset.sum_nonneg fun _ _=>sq_nonneg _)
  · intro i _
    apply mul_nonneg (hp i)
    apply Finset.sum_nonneg;intro x _
    split_ifs
    · simp
    · exact Finset.sum_nonneg fun _ _=>sq_nonneg _

theorem actualPalmClosedGraphBulkFullEnergyBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    (∑'e:Fin 4×Site×Finset Site,actualPalmPhysicalBulkTerm p a.1 e.1 e.2.1 e.2.2)≤
      ENNReal.ofReal (-8*(inner ℂ a.1 a.2).re):=by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le;intro P
  let T:=P.image (fun e:Fin 4×Site×Finset Site=>e.2.1)
  let U:=P.image (fun e:Fin 4×Site×Finset Site=>e.2.2)
  have hsub:P⊆(Finset.univ:Finset (Fin 4)).product (T.product U):=by
    intro e he
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr
       ⟨Finset.mem_image.mpr ⟨e,he,rfl⟩,Finset.mem_image.mpr ⟨e,he,rfl⟩⟩⟩
  calc
    _≤∑e∈(Finset.univ:Finset (Fin 4)).product (T.product U),actualPalmPhysicalBulkTerm p a.1 e.1 e.2.1 e.2.2:=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>zero_le _)
    _=∑i:Fin 4,∑x∈T,∑B∈U,actualPalmPhysicalBulkTerm p a.1 i x B:=by
      change (∑e∈(Finset.univ:Finset (Fin 4)) ×ˢ (T ×ˢ U),actualPalmPhysicalBulkTerm p a.1 e.1 e.2.1 e.2.2)=_
      rw [Finset.sum_product];apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_product]
    _=ENNReal.ofReal (actualPalmPhysicalBulkFiniteEnergy p a.1 (fun _=>T) (fun _ _=>U)):=
      actualPalmPhysicalBulkFiniteRectangle p hp a.1 T U
    _≤_:=ENNReal.ofReal_le_ofReal (actualPalmClosedGraphBulkFiniteEnergyBound ρ hρ hρ1 p hp hpos a ha _ _)

#print axioms actualPalmClosedGraphBulkFullEnergyBound
end
end ASEPTwoPin
