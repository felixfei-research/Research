import LiebActualDensityWeightedFibre

/-! Density-weighted physical slot estimates also hold for an
arbitrary L² numerator D, by setting it to zero on the density
nodes. This is crucial when subtracting two derivative numerators
whose zero sets differ. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "J" => Fin (N+1)
local notation "V" => ActualSpinFibre N s K

theorem actual_density_weighted_slot_bound (r D : E→ℝ) (v : X→V)
    (hr : Measurable r) (hD : Measurable D) (hDM : MemLp D 2) (hv : MemLp v 2)
    (hR : ∀ᵐ x ∂volume,(r x)^2=actualSpinPhysicalDensity v x)
    (hSym : ∀ σ : Equiv.Perm J,∀ᵐ x ∂volume,‖v (actualPhysicalPermute σ x)‖=‖v x‖)
    (j : J) :
    MemLp (actualDensityWeightedSlot r D v j) 2 ∧
      (∫ x,‖actualDensityWeightedSlot r D v j x‖^2)≤(∫ x,(D x)^2)/((N+1:ℕ):ℝ) := by
  let D' := {x | r x≠0}.indicator D
  have hSet : MeasurableSet {x | r x≠0} := (measurableSet_eq_fun hr measurable_const).compl
  have hM : Measurable D' := hD.indicator hSet
  have hM2 : MemLp D' 2 := hDM.indicator hSet
  have hZ : ∀ᵐ x ∂volume,r x=0→D' x=0 := Eventually.of_forall fun x hx=>by simp [D',hx]
  obtain ⟨hL,hEq⟩ := actual_density_weighted_slot_L2 r D' v hr hM hM2 hv hR hZ hSym j
  have he : actualDensityWeightedSlot r D' v j=actualDensityWeightedSlot r D v j := by
    funext x
    unfold actualDensityWeightedSlot D'
    by_cases h : r (x j)=0 <;> simp [h]
  rw [he] at hL hEq
  refine ⟨hL,hEq.le.trans ?_⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hI := (memLp_two_iff_integrable_sq hDM.aestronglyMeasurable).mp hDM
  have hI' := (memLp_two_iff_integrable_sq hM2.aestronglyMeasurable).mp hM2
  apply integral_mono hI' hI
  intro x
  by_cases h : r x=0 <;> simp [D',h,sq_nonneg]
#print axioms actual_density_weighted_slot_bound
end LiebFiniteSpinSewing
