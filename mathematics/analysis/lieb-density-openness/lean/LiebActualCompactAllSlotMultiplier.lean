import LiebActualCompactSlotMultiplierBound

/-! Transport the bounded compact Fubini estimate to every exact
physical slot using the measure-preserving permutation, without
assuming the currently multiplied field has permutation symmetry. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "J" => Fin (N+1)

theorem actual_spatial_box_permute (σ : Equiv.Perm J) (R : ℝ) (x:X) :
    actualPhysicalPermute σ x∈actualSpatialBox R ↔ x∈actualSpatialBox R := by
  constructor
  · intro h i j
    have hh := h (σ.symm i) j
    simpa only [actual_physical_permute_apply,Equiv.apply_symm_apply] using hh
  · intro h i j
    exact h (σ i) j

theorem actual_bounded_compact_slot_multiplier_L2 (R M : ℝ) (hM : 0≤M)
    (v : X→H) (D : E→ℝ) (hv : MemLp v 2) (hD : MemLp D 2)
    (hB : ∀ x,‖v x‖≤M) (hZ : ∀ x∉actualSpatialBox R,v x=0) (j:J) :
    MemLp (fun x=>D (x j) • v x) 2 ∧
      (∫ x,‖D (x j) • v x‖^2)≤M^2*(volume (actualTailBox (N:=N) (d:=d) R)).toReal*(∫ x,(D x)^2) := by
  let σ := Equiv.swap (0:J) j
  let e := actualPhysicalPermute (d:=d) σ
  have he := actual_physical_permute_measure (d:=d) σ
  let u x := v (e x)
  have hu : MemLp u 2 := hv.comp_measurePreserving he
  have hU : ∀ x∉actualSpatialBox R,u x=0 := fun x hx=>hZ _ (fun hz=>hx ((actual_spatial_box_permute σ R x).mp hz))
  obtain ⟨hL,hI⟩ := actual_bounded_compact_head_multiplier_L2 R M hM u D hu hD (fun x=>hB _) hU
  have hEq (x:X) : D ((e x) j) • v (e x)=D (x 0) • u x := by
    simp only [e,u,actual_physical_permute_apply,σ,Equiv.swap_apply_right]
  have hm := hL.comp_measurePreserving (he.symm e)
  have hh : (fun x:X=>D (x 0) • u x) ∘ e.symm=(fun x=>D (x j) • v x) := by
    funext x
    have h := hEq (e.symm x)
    simpa only [Function.comp_apply,e.apply_symm_apply] using h.symm
  rw [hh] at hm
  refine ⟨hm,?_⟩
  rw [←he.integral_comp e.measurableEmbedding (fun x:X=>‖D (x j) • v x‖^2)]
  apply (le_of_eq ?_).trans hI
  apply integral_congr_ae
  filter_upwards [] with x
  rw [hEq]

theorem actual_bounded_compact_slot_multiplier_strong (R M : ℝ) (hM : 0≤M)
    (v : X→H) (D : ℕ→E→ℝ) (D0 : E→ℝ) (hv : MemLp v 2)
    (hD : ∀ n,MemLp (D n) 2) (hD0 : MemLp D0 2)
    (hB : ∀ x,‖v x‖≤M) (hZ : ∀ x∉actualSpatialBox R,v x=0) (j:J)
    (hS : Tendsto (fun n=>∫ x,(D n x-D0 x)^2) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,‖D n (x j) • v x-D0 (x j) • v x‖^2) atTop (𝓝 0) := by
  let C := M^2*(volume (actualTailBox (N:=N) (d:=d) R)).toReal
  have hUp n : (∫ x,‖D n (x j) • v x-D0 (x j) • v x‖^2)≤C*(∫ x,(D n x-D0 x)^2) := by
    have h := (actual_bounded_compact_slot_multiplier_L2 R M hM v (fun x=>D n x-D0 x) hv ((hD n).sub hD0) hB hZ j).2
    simpa only [sub_smul,C] using h
  exact squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) hUp
    (by simpa only [mul_zero] using hS.const_mul C)
#print axioms actual_spatial_box_permute
#print axioms actual_bounded_compact_slot_multiplier_L2
#print axioms actual_bounded_compact_slot_multiplier_strong
end LiebFiniteSpinSewing
