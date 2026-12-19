import SpanFixedWindows
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open Set Filter MeasureTheory
namespace BrownianSpanGlobal

def TyingShift {X : Type*} [TopologicalSpace X] (D : X → ℝ) (R : Set X) (z : ℝ) :=
  (∀ x ∈ R, D x + z ≠ 0) ∧ ∃ x ∈ closure R, D x+z=0

/-- The noncontact open convex region between the residual extremum and the
cut determines at most two exceptional normal coordinates. No tie property
or measurability of the full path law is assumed here. -/
theorem tyingShift_subset_pair {X : Type*} [TopologicalSpace X] {D : X → ℝ}
    {R : Set X} (hD : Continuous D) (hR : IsPreconnected R) (hN : R.Nonempty) :
    {z | TyingShift D R z} ⊆ {-sInf (D '' R), -sSup (D '' R)} := by
  intro z hz
  rcases hz with ⟨hzero,x,hx,heq⟩
  have hcl : -z ∈ closure (D '' R) := by
    convert mem_closure_image hD.continuousAt hx using 1
    linarith
  obtain ⟨a,ha⟩ := hN
  rcases lt_or_gt_of_ne (hzero a ha) with hneg | hpos
  · have hbelow : ∀ y ∈ D '' R, y ≤ -z := by
      rintro y ⟨b,hb,rfl⟩
      by_contra! hv
      have hi := hR.intermediate_value ha hb hD.continuousOn
        (show -z ∈ Icc (D a) (D b) from ⟨by linarith, hv.le⟩)
      obtain ⟨p,hp,hpval⟩ := hi
      exact hzero p hp (by linarith)
    have hs : sSup (D '' R) ≤ -z := csSup_le (show (D '' R).Nonempty from ⟨D a,a,ha,rfl⟩) hbelow
    have hc : closure (D '' R) ⊆ Iic (sSup (D '' R)) :=
      isClosed_Iic.closure_subset_iff.mpr (fun _ hy => le_csSup ⟨-z,hbelow⟩ hy)
    exact Or.inr (show z = -sSup (D '' R) by linarith [show -z ≤ sSup (D '' R) from hc hcl])
  · have habove : ∀ y ∈ D '' R, -z ≤ y := by
      rintro y ⟨b,hb,rfl⟩
      by_contra! hv
      have hi := hR.intermediate_value hb ha hD.continuousOn
        (show -z ∈ Icc (D b) (D a) from ⟨hv.le,by linarith⟩)
      obtain ⟨p,hp,hpval⟩ := hi
      exact hzero p hp (by linarith)
    have hs : -z ≤ sInf (D '' R) := le_csInf (show (D '' R).Nonempty from ⟨D a,a,ha,rfl⟩) habove
    have hc : closure (D '' R) ⊆ Ici (sInf (D '' R)) :=
      isClosed_Ici.closure_subset_iff.mpr (fun _ hy => csInf_le ⟨-z,habove⟩ hy)
    exact Or.inl (show z = -sInf (D '' R) by linarith [show sInf (D '' R) ≤ -z from hc hcl])

theorem tyingShift_null {X : Type*} [TopologicalSpace X] {D : X → ℝ}
    {R : Set X} (hD : Continuous D) (hR : IsPreconnected R) (hN : R.Nonempty)
    (μ : Measure ℝ) [NoAtoms μ] :
    μ {z | TyingShift D R z} = 0 := by
  apply le_antisymm _ bot_le
  calc
    _ ≤ μ ({-sInf (D '' R)} ∪ {-sSup (D '' R)}) := measure_mono (tyingShift_subset_pair hD hR hN)
    _ ≤ μ {-sInf (D '' R)} + μ {-sSup (D '' R)} := measure_union_le _ _
    _ = 0 := by simp

end BrownianSpanGlobal
