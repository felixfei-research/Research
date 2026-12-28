import ASEPActualPalmArrowPoissonLocalTaylor
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmArrowSquareCutoff (n:ℕ) (i:Fin 4):Finset Site:=
  (Finset.Icc (-(n:ℤ)) (n:ℤ)) ×ˢ (Finset.Icc (-(n:ℤ)) (n:ℤ))

theorem actualPalmArrowSquareCutoffMono (m n:ℕ) (hm:m≤n) (i:Fin 4):
    actualPalmArrowSquareCutoff m i⊆actualPalmArrowSquareCutoff n i:=by
  intro x hx
  simp only [actualPalmArrowSquareCutoff,Finset.mem_product,Finset.mem_Icc] at hx ⊢
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

theorem actualPalmArrowSquareExhausts (V:Finset Site):
    ∀ᶠn:ℕ in atTop,∀i:Fin 4,V⊆actualPalmArrowSquareCutoff n i:=by
  classical
  let R:=∑ x∈V,(x.1.natAbs+x.2.natAbs)
  filter_upwards [eventually_ge_atTop R] with n hn
  intro i x hx
  have h1:x.1.natAbs+x.2.natAbs≤R:=Finset.single_le_sum (f:=fun x:Site=>x.1.natAbs+x.2.natAbs) (fun x _=>Nat.zero_le _) hx
  simp only [actualPalmArrowSquareCutoff,Finset.mem_product,Finset.mem_Icc]
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

theorem actualPalmArrowSquareCutoffPowerEventually (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (V:Finset Site) (m:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hm:actualDegreeAtMost m g) (k:ℕ):
    let s:=Real.sqrt (ρ*(1-ρ))
    ∀ᶠn:ℕ in atTop,(actualPalmLocalGeneratorLinear p (actualPalmArrowSquareCutoff n)^k) (actualCylinderEval ρ s V g)=
       actualCylinderEval ρ s (actualPalmCylinderIterate ρ p V g k).1 (actualPalmCylinderIterate ρ p V g k).2:=by
  dsimp only
  let U:Finset Site:=(Finset.range k).biUnion fun j=>
    (Finset.univ:Finset (Fin 4)).biUnion fun i=>actualPalmBulkAffectedSites (actualPalmCylinderIterate ρ p V g j).1 (actualPalmDirection (actualNearestTagKind i))
  filter_upwards [actualPalmArrowSquareExhausts U] with n hn
  apply actualPalmLocalGeneratorPowerStable ρ hρ hρ1 p _ V m g hG hm k
  intro j hj i
  intro x hx
  apply hn i
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩⟩

#print axioms actualPalmArrowSquareExhausts
#print axioms actualPalmArrowSquareCutoffPowerEventually
end
end ASEPTwoPin
