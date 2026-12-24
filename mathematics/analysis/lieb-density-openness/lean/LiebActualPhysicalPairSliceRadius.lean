import LiebActualPhysicalPairSlice

/-! Under the exact t/c pair chart the physical center is fixed and
the genuine squared relative radius is R(0)²+2t². Thus its tube fibre
is a symmetric interval of half-width at most the physical cutoff.
This is the exact geometry needed to apply the line reflection bound. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal BigOperators
namespace LiebFiniteSpinSewing
variable {n d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (n+2)→E)
local notation "Y" => (Fin n→E)
local notation "Z" => (Fin d→ℝ)
local notation "R" => (ℝ×(Z×(Z×Y)))
local notation "P" => Position (d+1)

theorem actual_pair_slice_center_eq (j : Fin (d+1)) (t c : ℝ) (z0 z1 : Z) (y : Y) :
    center (fun i=>(WithLp.toLp 2 (actualPhysicalPairSlice j (t,c,z0,z1,y) i) : P))=
      center (fun i=>(WithLp.toLp 2 (actualPhysicalPairSlice j (0,c,z0,z1,y) i) : P)) := by
  rw [actual_physical_pair_slice_apply,actual_physical_pair_slice_apply]
  unfold center
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  congr 1
  apply PiLp.ext
  intro k
  simp only [PiLp.add_apply,PiLp.toLp_apply,add_zero,sub_zero]
  by_cases hk : k=j
  · subst k
    simp only [Fin.insertNth_apply_same]
    ring
  · obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hk
    rw [←hl]
    simp only [Fin.insertNth_apply_succAbove]

theorem actual_insert_position_norm_sq (j : Fin (d+1)) (t : ℝ) (z : Z) (μ : P) :
    ‖(WithLp.toLp 2 (j.insertNth t z) : P)-μ‖^2 =
      (t-μ j)^2+∑ l,(z l-μ (j.succAbove l))^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succAbove _ j]
  simp only [PiLp.sub_apply,PiLp.toLp_apply,Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove,Real.norm_eq_abs,sq_abs]

theorem actual_pair_slice_radius_sq (j : Fin (d+1)) (t c : ℝ) (z0 z1 : Z) (y : Y) :
    actualPhysicalRadiusSq (actualPhysicalPairSlice j (t,c,z0,z1,y))=
      actualPhysicalRadiusSq (actualPhysicalPairSlice j (0,c,z0,z1,y))+2*t^2 := by
  simp only [actualPhysicalRadiusSq,actual_physical_relative_CLM_apply]
  rw [actual_pair_slice_center_eq j t c z0 z1 y]
  let μ : P := center (fun i=>(WithLp.toLp 2 (actualPhysicalPairSlice j (0,c,z0,z1,y) i) : P))
  change (∑ k,‖(WithLp.toLp 2 (actualPhysicalPairSlice j (t,c,z0,z1,y) k) : P)-μ‖^2)=
    (∑ k,‖(WithLp.toLp 2 (actualPhysicalPairSlice j (0,c,z0,z1,y) k) : P)-μ‖^2)+2*t^2
  rw [actual_physical_pair_slice_apply,actual_physical_pair_slice_apply]
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,add_zero,sub_zero,actual_insert_position_norm_sq]
  ring

theorem actual_pair_slice_tube_interval (j : Fin (d+1)) (ell : ℝ) (hℓ : 0<ell)
    (c : ℝ) (z0 z1 : Z) (y : Y) (t : ℝ) :
    let b := actualPhysicalRadiusSq (actualPhysicalPairSlice j (0,c,z0,z1,y))
    let a := Real.sqrt ((4*ell^2-b)/2)
    actualPhysicalConfigRadius (actualPhysicalPairSlice j (t,c,z0,z1,y))≤2*ell ↔
      b≤4*ell^2 ∧ t∈Icc (-a) a := by
  let b := actualPhysicalRadiusSq (actualPhysicalPairSlice j (0,c,z0,z1,y))
  let a := Real.sqrt ((4*ell^2-b)/2)
  have hb : 0≤b := actual_physical_radius_sq_nonnegative _
  have hR := actual_physical_radius_nonnegative (actualPhysicalPairSlice j (t,c,z0,z1,y))
  change actualPhysicalConfigRadius (actualPhysicalPairSlice j (t,c,z0,z1,y))≤2*ell ↔ b≤4*ell^2 ∧ t∈Icc (-a) a
  rw [←sq_le_sq₀ hR (by positivity : 0≤2*ell),←actual_physical_radius_sq_eq,actual_pair_slice_radius_sq j t c z0 z1 y]
  change b+2*t^2≤(2*ell)^2 ↔ b≤4*ell^2 ∧ -a≤t ∧ t≤a
  constructor
  · intro h
    have hB : b≤4*ell^2 := by nlinarith only [h,sq_nonneg t]
    have ha : a^2=(4*ell^2-b)/2 := Real.sq_sqrt (by linarith)
    have hA : |t|≤a := by
      apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [sq_abs,ha]
      nlinarith only [h]
    exact ⟨hB,(abs_le.mp hA).1,(abs_le.mp hA).2⟩
  · rintro ⟨hB,ht1,ht2⟩
    have ha : a^2=(4*ell^2-b)/2 := Real.sq_sqrt (by linarith)
    have ht := (sq_le_sq₀ (abs_nonneg t) (Real.sqrt_nonneg _)).mpr (abs_le.mpr ⟨ht1,ht2⟩)
    rw [sq_abs,ha] at ht
    nlinarith only [ht]

theorem actual_pair_slice_halfwidth_bound (j : Fin (d+1)) (ell : ℝ) (hℓ : 0<ell)
    (c : ℝ) (z0 z1 : Z) (y : Y) :
    Real.sqrt ((4*ell^2-actualPhysicalRadiusSq (actualPhysicalPairSlice j (0,c,z0,z1,y)))/2)≤2*ell := by
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by positivity,by nlinarith only [actual_physical_radius_sq_nonnegative (actualPhysicalPairSlice j (0,c,z0,z1,y)),sq_nonneg ell]⟩

#print axioms actual_pair_slice_center_eq
#print axioms actual_insert_position_norm_sq
#print axioms actual_pair_slice_radius_sq
#print axioms actual_pair_slice_tube_interval
#print axioms actual_pair_slice_halfwidth_bound
end LiebFiniteSpinSewing
