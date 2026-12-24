import CriticalRange.LiteralCriticalAffineTiling
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Homeomorph.Lemmas

/-! Actual closed unit-cube grid in the isotropic Euclidean parameter
space. Real endpoints at 1 are assigned a final cell; boundaries may
belong to multiple cells. The verified affine tiling expectation
argument gives mass additivity and spatial null overlap, without any
parametric or spatial injectivity premise. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace CriticalRange
noncomputable section

def literalCriticalUnitCube (N : ℕ) : Set (ParameterEuclidean N) :=
  {u | ∀ i, u i ∈ Icc (0:ℝ) 1}

theorem isCompact_literalCriticalUnitCube (N : ℕ) :
    IsCompact (literalCriticalUnitCube N) := by
  let e := PiLp.homeomorph (2:ℝ≥0∞) (fun _ : Fin N => ℝ)
  let S : Set (Fin N → ℝ) := Set.pi univ (fun _ => Icc (0:ℝ) 1)
  have hEq : literalCriticalUnitCube N = e ⁻¹' S := by
    ext u
    change (∀ i : Fin N, u i ∈ Icc (0:ℝ) 1) ↔
      ∀ i ∈ (univ : Set (Fin N)), u i ∈ Icc (0:ℝ) 1
    simp only [mem_univ,true_implies]
  rw [hEq]
  exact e.isCompact_preimage.2 (isCompact_univ_pi (fun _ => isCompact_Icc))

/-- Grid origin before parameter division by n. -/
def literalCriticalLatticeOrigin {N n : ℕ} (j : Fin N → Fin n) : ParameterEuclidean N :=
  WithLp.toLp (2:ℝ≥0∞) (fun i => ((j i).val : ℝ))

theorem literal_critical_unit_cube_coordinate_capture {n : ℕ} (hn : 0<n) {r : ℝ}
    (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ k : Fin n, (k.val : ℝ) ≤ (n:ℝ)*r ∧ (n:ℝ)*r ≤ (k.val : ℝ)+1 := by
  have hnR : (0:ℝ)<n := Nat.cast_pos.mpr hn
  by_cases he : r=1
  · subst r
    let k : Fin n := ⟨n-1, by omega⟩
    have hk : k.val+1=n := Nat.sub_add_cancel hn
    have hkR : (k.val:ℝ)+1=n := by exact_mod_cast hk
    exact ⟨k,by rw [mul_one]; linarith only [hkR],by rw [mul_one,hkR]⟩
  · have hlt : (n:ℝ)*r < n := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left (lt_of_le_of_ne hr.2 he) hnR
    have hnneg : 0 ≤ (n:ℝ)*r := mul_nonneg hnR.le hr.1
    let k : Fin n := ⟨⌊(n:ℝ)*r⌋₊,(Nat.floor_lt hnneg).2 hlt⟩
    exact ⟨k,Nat.floor_le hnneg,(Nat.lt_floor_add_one ((n:ℝ)*r)).le⟩

/-- The full parameter cube is exactly the union of its actual affine
closed mesh cells. No disjointness premise is added or claimed. -/
theorem literal_critical_unit_cube_grid_cover (N n : ℕ) (hn : 0<n) :
    literalCriticalUnitCube N = ⋃ j : Fin N → Fin n,
      literalAffineParameterCell (n:ℝ)⁻¹ ((n:ℝ)⁻¹ • literalCriticalLatticeOrigin j)
        (literalCriticalUnitCube N) := by
  classical
  have hnR : (0:ℝ)<n := Nat.cast_pos.mpr hn
  ext u
  constructor
  · intro hu
    choose j hj using fun i : Fin N => literal_critical_unit_cube_coordinate_capture hn (hu i)
    let v : ParameterEuclidean N := (n:ℝ) • u-literalCriticalLatticeOrigin j
    have hv : v ∈ literalCriticalUnitCube N := by
      intro i
      change (0:ℝ) ≤ (n:ℝ)*u i-((j i).val:ℝ) ∧ (n:ℝ)*u i-((j i).val:ℝ)≤1
      constructor <;> linarith only [(hj i).1,(hj i).2]
    apply mem_iUnion.mpr
    refine ⟨j, v, hv, ?_⟩
    change (n:ℝ)⁻¹ • literalCriticalLatticeOrigin j+(n:ℝ)⁻¹ • v = u
    dsimp only [v]
    rw [smul_sub,smul_smul,inv_mul_cancel₀ hnR.ne',one_smul]
    abel
  · intro hu
    obtain ⟨j,v,hv,rfl⟩ := mem_iUnion.mp hu
    intro i
    have hjNat : (j i).val+1≤n := (j i).isLt
    have hjR : ((j i).val:ℝ)+1≤n := by exact_mod_cast hjNat
    have hsum : 0≤((j i).val:ℝ)+v i :=
      add_nonneg (Nat.cast_nonneg _) (hv i).1
    have hle : ((j i).val:ℝ)+v i≤n := by linarith only [(hv i).2,hjR]
    change (0:ℝ) ≤ (n:ℝ)⁻¹*((j i).val:ℝ)+(n:ℝ)⁻¹*v i ∧
      (n:ℝ)⁻¹*((j i).val:ℝ)+(n:ℝ)⁻¹*v i≤1
    rw [← mul_add]
    exact ⟨mul_nonneg (inv_nonneg.mpr hnR.le) hsum,
      (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hnR.le)).trans_eq (inv_mul_cancel₀ hnR.ne')⟩

theorem literal_critical_unit_cube_grid_weights (N n : ℕ) (hn : 0<n) :
    (∑ _j : Fin N → Fin n, ((n:ℝ)⁻¹)^N)=1 := by
  have hnR : (0:ℝ)<n := Nat.cast_pos.mpr hn
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,inv_pow,mul_inv_cancel₀ (pow_ne_zero N hnR.ne')]

/-- Actual finite-grid tiling: on the original process, the critical
Hausdorff mass of the unit-cube range equals the sum of its literal
physical mesh-range masses almost surely. The named HLY bound is
an explicit integrability input and no overlap hypothesis is present. -/
theorem literal_critical_unit_cube_grid_mass_ae_sum
    {Ω : Type} [MeasurableSpace Ω] {d N : ℕ} (hd : 0<d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H) (hH : 0<H)
    (hcrit : H*(d:ℝ)=(N:ℝ))
    (hUpper : HLYGammaZeroExternalCoverBound P x (literalCriticalUnitCube N))
    (n : ℕ) (hn : 0<n) :
    ∀ᵐ ω ∂P, literalCriticalMassOnParameterSet x (literalCriticalUnitCube N) ω =
      ∑ j : Fin N → Fin n,
        literalCriticalMassOnParameterSet x
          (literalAffineParameterCell (n:ℝ)⁻¹ ((n:ℝ)⁻¹ • literalCriticalLatticeOrigin j)
            (literalCriticalUnitCube N)) ω := by
  have hnR : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have h := literal_critical_affine_tiling_eq_and_null_overlap hd P x hx hcx H law hH hcrit
    (literalCriticalUnitCube N) (isCompact_literalCriticalUnitCube N)
    (fun _ : Fin N → Fin n => (n:ℝ)⁻¹)
    (fun j : Fin N → Fin n => (n:ℝ)⁻¹ • literalCriticalLatticeOrigin j)
    (fun _ => inv_pos.mpr hnR) (literal_critical_unit_cube_grid_cover N n hn)
    (literal_critical_unit_cube_grid_weights N n hn) hUpper
  exact h.2.mono fun _ hω => hω.1

end
end CriticalRange
