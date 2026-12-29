import ASEPFiniteRangeLocalGeneratorPowerStable
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

def asepFiniteRangeArrowSquareCutoff (n:ℕ) (i:Site):Finset Site:=
  (Finset.Icc (-(n:ℤ)) (n:ℤ)) ×ˢ (Finset.Icc (-(n:ℤ)) (n:ℤ))

theorem asepFiniteRangeArrowSquareCutoffMono (m n:ℕ) (hm:m≤n) (i:Site):
    asepFiniteRangeArrowSquareCutoff m i⊆asepFiniteRangeArrowSquareCutoff n i:=by
  intro x hx
  simp only [asepFiniteRangeArrowSquareCutoff,Finset.mem_product,Finset.mem_Icc] at hx ⊢
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

theorem asepFiniteRangeArrowSquareExhausts (V:Finset Site):
    ∀ᶠn:ℕ in atTop,∀i:Site,V⊆asepFiniteRangeArrowSquareCutoff n i:=by
  classical
  let R:=∑ x∈V,(x.1.natAbs+x.2.natAbs)
  filter_upwards [eventually_ge_atTop R] with n hn
  intro i x hx
  have h1:x.1.natAbs+x.2.natAbs≤R:=Finset.single_le_sum (f:=fun x:Site=>x.1.natAbs+x.2.natAbs) (fun x _=>Nat.zero_le _) hx
  simp only [asepFiniteRangeArrowSquareCutoff,Finset.mem_product,Finset.mem_Icc]
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

theorem asepFiniteRangeArrowSquareCutoffPowerEventually (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (k:ℕ):
    let s:=Real.sqrt (ρ*(1-ρ))
    ∀ᶠn:ℕ in atTop,(asepFiniteRangeLocalGeneratorLinear D p (asepFiniteRangeArrowSquareCutoff n)^k) (actualCylinderEval ρ s V g)=
       actualCylinderEval ρ s (asepFiniteRangeCylinderIterate ρ D p V g k).1 (asepFiniteRangeCylinderIterate ρ D p V g k).2:=by
  dsimp only
  let U:Finset Site:=(Finset.range k).biUnion fun j=>
    D.biUnion fun i=>actualPalmBulkAffectedSites (asepFiniteRangeCylinderIterate ρ D p V g j).1 i
  filter_upwards [asepFiniteRangeArrowSquareExhausts U] with n hn
  apply asepFiniteRangeLocalGeneratorPowerStable ρ hρ hρ1 D p _ V g hG k
  intro j hj i hi
  intro x hx
  apply hn i
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,Finset.mem_biUnion.mpr ⟨i,hi,hx⟩⟩

#print axioms asepFiniteRangeArrowSquareExhausts
#print axioms asepFiniteRangeArrowSquareCutoffPowerEventually
end
end ASEPTwoPin
