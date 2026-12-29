import ASEPActualPalmPinnedAffectedRowMass
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualPinnedShiftedRowTest (m:ℕ) (k:ℤ) (z:Site) (D:Finset ℤ) (g:Finset Site→ℂ) (B:Finset Site):ℂ:=
  if B.card=m ∧ ∃y∈B,y.2∈D then pinSlice z g (verticalShiftCloud k B) else 0

theorem actualVerticalRowShiftHit (k:ℤ) (B:Finset Site) (D:Finset ℤ):
    (∃ y∈verticalShiftCloud k B,y.2∈D.image (·+k)) ↔ ∃y∈B,y.2∈D:=by
  constructor
  · rintro ⟨y,hy,hd⟩
    obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hy
    obtain ⟨q,hq,he⟩:=Finset.mem_image.mp hd
    change q+k=x.2+k at he
    exact ⟨x,hx,by rwa [add_right_cancel he] at hq⟩
  · rintro ⟨y,hy,hd⟩
    exact ⟨verticalShiftSite k y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,Finset.mem_image.mpr ⟨y.2,hd,rfl⟩⟩

theorem actualPinnedShiftedRowTestExact (m:ℕ) (k:ℤ) (z:Site) (D:Finset ℤ) (g:Finset Site→ℂ) (B:Finset Site):
    actualPinnedShiftedRowTest m k z D g B=
      actualPinnedParentRowMask m z (D.image (·+k)) g (verticalShiftCloud k B):=by
  unfold actualPinnedShiftedRowTest actualPinnedParentRowMask
  simp only [verticalShiftCloud_card,actualVerticalRowShiftHit]

theorem actualPinnedShiftedRowTestL2 (m:ℕ) (k:ℤ) (z:Site) (D:Finset ℤ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖actualPinnedShiftedRowTest m k z D g B‖^2:=by
  let e:=actualCylinderCloudEquiv (verticalShiftEquiv k)
  have h:Summable (fun B=>‖pinSlice z g (e B)‖^2):=(pinSlice_l2 g z hg).comp_injective e.injective
  apply h.of_nonneg_of_le (fun _=>sq_nonneg _) _
  intro B;unfold actualPinnedShiftedRowTest
  change ‖if B.card=m ∧ ∃y∈B,y.2∈D then pinSlice z g (e B) else 0‖^2≤_
  split_ifs <;> simp

theorem actualPinnedShiftedRowTestMass (m:ℕ) (k:ℤ) (z:Site) (D:Finset ℤ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (hG:∀B,B.card≠m+1→g B=0):
    (∑'B,ENNReal.ofReal (‖actualPinnedShiftedRowTest m k z D g B‖^2))≤
      (D.card:ℝ≥0∞)*4*(m:ℝ≥0∞)*complexExchangeEnergy (m+1) g:=by
  simp_rw [actualPinnedShiftedRowTestExact]
  let e:=actualCylinderCloudEquiv (verticalShiftEquiv k)
  change (∑'B,ENNReal.ofReal (‖actualPinnedParentRowMask m z (D.image (·+k)) g (e B)‖^2))≤_
  rw [e.tsum_eq (fun B=>ENNReal.ofReal (‖actualPinnedParentRowMask m z (D.image (·+k)) g B‖^2))]
  have h:=actualPinnedParentRowMassBound m z (D.image (·+k)) g hg hG
  rwa [Finset.card_image_of_injective _ (fun x y h=>add_right_cancel h)] at h

#print axioms actualPinnedShiftedRowTestMass
end
end ASEPTwoPin
