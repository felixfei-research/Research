import LiebActualPairCoordinateShear

/-! Pair-coordinate chart for the first two physical particles. The
literal parameter t changes just the j-th coordinate by opposite
increments; the c sum, every other coordinate and all remaining
particles are retained. Its product measure is exactly preserved. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace LiebFiniteSpinSewing

def actualSwapFirstTwoTail (A B C : Type*) [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] :
    A×(B×C)≃ᵐ B×(A×C) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl C)).trans MeasurableEquiv.prodAssoc)

theorem actual_swap_first_two_tail_apply {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] (a : A) (b : B) (c : C) :
    actualSwapFirstTwoTail A B C (a,b,c)=(b,a,c) := rfl

theorem actual_swap_first_two_tail_measure (A B C : Type*)
    [MeasureSpace A] [MeasureSpace B] [MeasureSpace C] [SFinite (volume:Measure A)]
    [SFinite (volume:Measure B)] [SFinite (volume:Measure C)] :
    MeasurePreserving (actualSwapFirstTwoTail A B C) volume volume := by
  unfold actualSwapFirstTwoTail
  exact ((volume_preserving_prodAssoc (α₁:=A) (β₁:=B) (γ₁:=C)).symm MeasurableEquiv.prodAssoc).trans
    ((Measure.measurePreserving_swap (μ:=(volume:Measure A)) (ν:=(volume:Measure B))).prod
      (MeasurePreserving.id (volume:Measure C)) |>.trans volume_preserving_prodAssoc)

variable {n d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (n+2)→E)
local notation "Y" => (Fin n→E)
local notation "Z" => (Fin d→ℝ)
local notation "R" => (ℝ×(Z×(Z×Y)))
local notation "Q" => (ℝ×R)

def actualPhysicalPairReorder (n d : ℕ) :
    ℝ×(ℝ×((Fin d→ℝ)×((Fin d→ℝ)×(Fin n→Fin (d+1)→ℝ))))≃ᵐ ((Fin d→ℝ)×ℝ)×(((Fin d→ℝ)×ℝ)×(Fin n→Fin (d+1)→ℝ)) :=
  (MeasurableEquiv.refl ℝ).prodCongr (actualSwapFirstTwoTail ℝ (Fin d→ℝ) ((Fin d→ℝ)×(Fin n→Fin (d+1)→ℝ))) |>.trans
    (actualSwapFirstTwoTail ℝ (Fin d→ℝ) (ℝ×((Fin d→ℝ)×(Fin n→Fin (d+1)→ℝ)))) |>.trans
    MeasurableEquiv.prodAssoc.symm |>.trans
    ((MeasurableEquiv.refl ((Fin d→ℝ)×ℝ)).prodCongr
      ((actualSwapFirstTwoTail ℝ (Fin d→ℝ) (Fin n→Fin (d+1)→ℝ)).trans MeasurableEquiv.prodAssoc.symm))

theorem actual_physical_pair_reorder_apply (u v : ℝ) (z0 z1 : Z) (y : Y) :
    actualPhysicalPairReorder n d (u,v,z0,z1,y)=((z0,u),(z1,v),y) := rfl

theorem actual_physical_pair_reorder_measure :
    MeasurePreserving (actualPhysicalPairReorder n d) volume volume := by
  unfold actualPhysicalPairReorder
  have h1 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr (actualSwapFirstTwoTail ℝ Z (Z×Y))) volume volume :=
    (MeasurePreserving.id (volume:Measure ℝ)).prod (actual_swap_first_two_tail_measure ℝ Z (Z×Y))
  have h2 := actual_swap_first_two_tail_measure ℝ Z (ℝ×(Z×Y))
  have h3 := (volume_preserving_prodAssoc (α₁:=Z) (β₁:=ℝ) (γ₁:=ℝ×(Z×Y))).symm MeasurableEquiv.prodAssoc
  have h4 := (actual_swap_first_two_tail_measure ℝ Z Y).trans
    ((volume_preserving_prodAssoc (α₁:=Z) (β₁:=ℝ) (γ₁:=Y)).symm MeasurableEquiv.prodAssoc)
  exact (((h1.trans h2).trans h3).trans ((MeasurePreserving.id (volume:Measure (Z×ℝ))).prod h4))

def actualPhysicalPairSlice (j : Fin (d+1)) : Q≃ᵐ X :=
  MeasurableEquiv.prodAssoc.symm.trans (actualPairCoordinateShear.prodCongr (MeasurableEquiv.refl (Z×(Z×Y)))) |>.trans
    MeasurableEquiv.prodAssoc |>.trans (actualPhysicalPairReorder n d) |>.trans
    ((actualRetainedCoordinateSplit j).prodCongr ((actualRetainedCoordinateSplit j).prodCongr (MeasurableEquiv.refl Y))) |>.trans
    ((MeasurableEquiv.refl E).prodCongr (actualPhysicalConsSplit n d)) |>.trans
    (actualPhysicalConsSplit (n+1) d)

theorem actual_physical_pair_slice_apply (j : Fin (d+1)) (t c : ℝ) (z0 z1 : Z) (y : Y) :
    actualPhysicalPairSlice j (t,c,z0,z1,y)=Fin.cons (j.insertNth (c/2+t) z0)
      (Fin.cons (j.insertNth (c/2-t) z1) y) := by
  change actualPhysicalConsSplit (n+1) d (actualRetainedCoordinateSplit j (z0,c/2+t),
    actualPhysicalConsSplit n d (actualRetainedCoordinateSplit j (z1,c/2-t),y))=_
  rw [actual_physical_cons_split_apply,actual_physical_cons_split_apply,
    actualRetainedCoordinateSplit_apply,actualRetainedCoordinateSplit_apply]

theorem actual_physical_pair_slice_measure (j : Fin (d+1)) :
    MeasurePreserving (actualPhysicalPairSlice j : Q→X) volume volume := by
  unfold actualPhysicalPairSlice
  have h1 := (volume_preserving_prodAssoc (α₁:=ℝ) (β₁:=ℝ) (γ₁:=Z×(Z×Y))).symm MeasurableEquiv.prodAssoc
  have h2 := actual_pair_coordinate_shear_measure.prod (MeasurePreserving.id (volume:Measure (Z×(Z×Y))))
  have h3 := volume_preserving_prodAssoc (α₁:=ℝ) (β₁:=ℝ) (γ₁:=Z×(Z×Y))
  have h4 := actual_physical_pair_reorder_measure (n:=n) (d:=d)
  have h5 := (actualRetainedCoordinateSplit_measure j).prod
    ((actualRetainedCoordinateSplit_measure j).prod (MeasurePreserving.id (volume:Measure Y)))
  have h6 := (MeasurePreserving.id (volume:Measure E)).prod (actual_physical_cons_split_measure n d)
  have h7 := actual_physical_cons_split_measure (n+1) d
  exact ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7)

#print axioms actual_swap_first_two_tail_apply
#print axioms actual_swap_first_two_tail_measure
#print axioms actual_physical_pair_reorder_apply
#print axioms actual_physical_pair_reorder_measure
#print axioms actual_physical_pair_slice_apply
#print axioms actual_physical_pair_slice_measure
end LiebFiniteSpinSewing
