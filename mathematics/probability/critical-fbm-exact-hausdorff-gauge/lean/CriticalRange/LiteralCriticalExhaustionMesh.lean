import CriticalRange.LiteralCriticalPositiveAffineCubeMass
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Actual symmetric compact-cube exhaustion of the entire isotropic
parameter space, and its genuine rescaled closed finite grid meshes.
The cells cover each cube, have exactly its summed volume, and shrink
in the topological sense needed for the local occupation comparison.
No probabilistic, image-injectivity, or overlap premise here. -/

open Set Filter Bornology Function MeasureTheory
open scoped ENNReal BigOperators Pointwise

namespace CriticalRange
noncomputable section

def literalCriticalExhaustionLength (r : ℕ) : ℝ := 2*((r:ℝ)+1)

def literalCriticalExhaustionAnchor (N r : ℕ) : ParameterEuclidean N :=
  WithLp.toLp (2:ℝ≥0∞) (fun _ => -((r:ℝ)+1))

def literalCriticalExhaustionCube (N r : ℕ) : Set (ParameterEuclidean N) :=
  literalAffineParameterCell (literalCriticalExhaustionLength r)
    (literalCriticalExhaustionAnchor N r) (literalCriticalUnitCube N)

def literalCriticalExhaustionMeshScale (r n : ℕ) : ℝ :=
  literalCriticalExhaustionLength r * (((n:ℝ)+1)⁻¹)

def literalCriticalExhaustionMeshAnchor {N : ℕ} (r n : ℕ)
    (j : Fin N → Fin (n+1)) : ParameterEuclidean N :=
  literalCriticalExhaustionAnchor N r +
    literalCriticalExhaustionMeshScale r n • literalCriticalLatticeOrigin j

def literalCriticalExhaustionMesh (N r n : ℕ) (j : Fin N → Fin (n+1)) :
    Set (ParameterEuclidean N) :=
  literalAffineParameterCell (literalCriticalExhaustionMeshScale r n)
    (literalCriticalExhaustionMeshAnchor r n j) (literalCriticalUnitCube N)

theorem literal_critical_exhaustion_length_pos (r : ℕ) : 0<literalCriticalExhaustionLength r := by
  unfold literalCriticalExhaustionLength
  positivity

theorem literal_critical_exhaustion_mesh_scale_pos (r n : ℕ) :
    0<literalCriticalExhaustionMeshScale r n := by
  exact mul_pos (literal_critical_exhaustion_length_pos r) (inv_pos.mpr (by positivity))

theorem isCompact_literal_critical_affine_cube (N : ℕ) (a : ℝ) (b : ParameterEuclidean N) :
    IsCompact (literalAffineParameterCell a b (literalCriticalUnitCube N)) :=
  (isCompact_literalCriticalUnitCube N).image (continuous_const.add (continuous_id.const_smul a))

theorem volume_literal_critical_affine_cube (N : ℕ) {a : ℝ} (ha : 0≤a)
    (b : ParameterEuclidean N) :
    (volume : Measure (ParameterEuclidean N)) (literalAffineParameterCell a b
      (literalCriticalUnitCube N)) = ENNReal.ofReal (a^N) := by
  let Q := literalCriticalUnitCube N
  have hEq : literalAffineParameterCell a b Q = (fun u : ParameterEuclidean N => b+u) '' (a • Q) := by
    change (fun u : ParameterEuclidean N => b+a • u) '' Q =
      (fun u : ParameterEuclidean N => b+u) '' ((fun u : ParameterEuclidean N => a • u) '' Q)
    simp only [image_image,Function.comp_def]
  rw [hEq,image_add_left,measure_preimage_add,Measure.addHaar_smul_of_nonneg volume ha,
    finrank_euclideanSpace_fin,volume_literal_critical_unit_cube,mul_one]

theorem literal_critical_affine_cube_mem_iff {N : ℕ} {a : ℝ} (ha : 0<a)
    (b u : ParameterEuclidean N) :
    u ∈ literalAffineParameterCell a b (literalCriticalUnitCube N) ↔
      ∀ i : Fin N, b i≤u i ∧ u i≤b i+a := by
  constructor
  · rintro ⟨v,hv,rfl⟩ i
    change b i≤b i+a*v i ∧ b i+a*v i≤b i+a
    have h0 : 0≤a*v i := mul_nonneg ha.le (hv i).1
    have h1 : a*v i≤a := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hv i).2 ha.le
    constructor <;> linarith only [h0,h1]
  · intro hu
    let v : ParameterEuclidean N := a⁻¹ • (u-b)
    have hv : v ∈ literalCriticalUnitCube N := by
      intro i
      change (0:ℝ)≤a⁻¹*(u i-b i) ∧ a⁻¹*(u i-b i)≤1
      refine ⟨mul_nonneg (inv_nonneg.mpr ha.le) (sub_nonneg.mpr (hu i).1),?_⟩
      have h : u i-b i≤a := by linarith only [(hu i).2]
      exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ha.le)).trans_eq (inv_mul_cancel₀ ha.ne')
    refine ⟨v,hv,?_⟩
    change b+a • (a⁻¹ • (u-b)) = u
    rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    abel

theorem literal_critical_exhaustion_cube_mem_iff {N r : ℕ} (u : ParameterEuclidean N) :
    u ∈ literalCriticalExhaustionCube N r ↔ ∀ i : Fin N, |u i|≤(r:ℝ)+1 := by
  rw [literalCriticalExhaustionCube,literal_critical_affine_cube_mem_iff
    (literal_critical_exhaustion_length_pos r)]
  constructor
  · intro h i
    have hi := h i
    change -((r:ℝ)+1)≤u i ∧ u i≤-((r:ℝ)+1)+2*((r:ℝ)+1) at hi
    exact abs_le.mpr ⟨hi.1,by linarith only [hi.2]⟩
  · intro h i
    obtain ⟨hl,hu⟩ := abs_le.mp (h i)
    change -((r:ℝ)+1)≤u i ∧ u i≤-((r:ℝ)+1)+2*((r:ℝ)+1)
    exact ⟨hl,by linarith only [hu]⟩

theorem literal_critical_exhaustion_cube_monotone (N : ℕ) :
    Monotone (literalCriticalExhaustionCube N) := by
  intro r s hrs u hu
  rw [literal_critical_exhaustion_cube_mem_iff] at hu ⊢
  intro i
  exact (hu i).trans (add_le_add_right (Nat.cast_le.mpr hrs) 1)

theorem literal_critical_exhaustion_cube_union (N : ℕ) :
    (⋃ r, literalCriticalExhaustionCube N r) = univ := by
  apply eq_univ_iff_forall.mpr
  intro u
  obtain ⟨r,hr⟩ := exists_nat_ge ‖u‖
  refine mem_iUnion.mpr ⟨r,(literal_critical_exhaustion_cube_mem_iff u).mpr ?_⟩
  intro i
  have hi : |u i| ≤ ‖u‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
  exact hi.trans (hr.trans (le_add_of_nonneg_right zero_le_one))

theorem literal_critical_exhaustion_mesh_cover (N r n : ℕ) :
    (⋃ j, literalCriticalExhaustionMesh N r n j) = literalCriticalExhaustionCube N r := by
  let g (u : ParameterEuclidean N) :=
    literalCriticalExhaustionAnchor N r + literalCriticalExhaustionLength r • u
  let a : ℝ := (((n+1:ℕ):ℝ)⁻¹)
  have ha (j : Fin N → Fin (n+1)) :
      g '' literalAffineParameterCell a (a • literalCriticalLatticeOrigin j)
        (literalCriticalUnitCube N) = literalCriticalExhaustionMesh N r n j := by
    simp only [g,a,literalCriticalExhaustionMesh,literalCriticalExhaustionMeshAnchor,
      literalCriticalExhaustionMeshScale,literalAffineParameterCell,image_image,
      Function.comp_def,Nat.cast_succ,smul_add,smul_smul,add_assoc]
  symm
  change g '' literalCriticalUnitCube N = _
  calc
    _ = g '' (⋃ j : Fin N → Fin (n+1), literalAffineParameterCell a
        (a • literalCriticalLatticeOrigin j) (literalCriticalUnitCube N)) :=
      congrArg (fun U : Set (ParameterEuclidean N) => g '' U)
        (literal_critical_unit_cube_grid_cover N (n+1) (Nat.succ_pos n))
    _ = ⋃ j : Fin N → Fin (n+1), g '' literalAffineParameterCell a
        (a • literalCriticalLatticeOrigin j) (literalCriticalUnitCube N) := image_iUnion
    _ = _ := iUnion_congr ha

theorem literal_critical_exhaustion_mesh_volume_sum (N r n : ℕ) :
    (∑ j : Fin N → Fin (n+1),
      (volume : Measure (ParameterEuclidean N)) (literalCriticalExhaustionMesh N r n j)) =
      (volume : Measure (ParameterEuclidean N)) (literalCriticalExhaustionCube N r) := by
  let a := literalCriticalExhaustionLength r
  let b : ℝ := (((n+1:ℕ):ℝ)⁻¹)
  have hab : 0≤literalCriticalExhaustionMeshScale r n :=
    (literal_critical_exhaustion_mesh_scale_pos r n).le
  have ha : 0≤a := (literal_critical_exhaustion_length_pos r).le
  have hAB : literalCriticalExhaustionMeshScale r n = a*b := by
    simp only [a,b,Nat.cast_succ,literalCriticalExhaustionMeshScale]
  have hOuter : (volume : Measure (ParameterEuclidean N)) (literalCriticalExhaustionCube N r) =
      ENNReal.ofReal (a^N) :=
    volume_literal_critical_affine_cube N (a:=a) ha (literalCriticalExhaustionAnchor N r)
  have hInner (i : Fin N → Fin (n+1)) :
      (volume : Measure (ParameterEuclidean N)) (literalCriticalExhaustionMesh N r n i) =
        ENNReal.ofReal ((literalCriticalExhaustionMeshScale r n)^N) :=
    volume_literal_critical_affine_cube N hab (literalCriticalExhaustionMeshAnchor r n i)
  rw [hOuter]
  simp_rw [hInner]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => pow_nonneg hab N)]
  apply congrArg ENNReal.ofReal
  have hWeight : (∑ _i : Fin N → Fin (n+1), b^N) = 1 :=
    literal_critical_unit_cube_grid_weights N (n+1) (Nat.succ_pos n)
  calc
    _ = ∑ _i : Fin N → Fin (n+1), a^N*b^N := by simp only [hAB,mul_pow]
    _ = a^N*(∑ _i : Fin N → Fin (n+1), b^N) := (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [hWeight,mul_one]

theorem literal_critical_affine_cube_diam (N : ℕ) (a : ℝ) (b : ParameterEuclidean N) :
    Metric.diam (literalAffineParameterCell a b (literalCriticalUnitCube N)) =
      |a| * Metric.diam (literalCriticalUnitCube N) := by
  have hEq : literalAffineParameterCell a b (literalCriticalUnitCube N) =
      (fun t : ParameterEuclidean N => b+t) '' (a • literalCriticalUnitCube N) := by
    change (fun t : ParameterEuclidean N => b+a • t) '' literalCriticalUnitCube N =
      (fun t : ParameterEuclidean N => b+t) '' ((fun t : ParameterEuclidean N => a • t) '' literalCriticalUnitCube N)
    simp only [image_image,Function.comp_def]
  rw [hEq,(isometry_add_left b).diam_image,diam_smul₀,Real.norm_eq_abs]

/-- Every sufficiently fine cell containing the chosen point lies
inside any prescribed open neighborhood, with no refinement premise. -/
theorem literal_critical_exhaustion_mesh_fine (N r : ℕ) (t : ParameterEuclidean N)
    (V : Set (ParameterEuclidean N)) (hV : IsOpen V) (ht : t ∈ V) :
    ∃ n : ℕ, ∀ j ≥ n, ∀ i, t ∈ literalCriticalExhaustionMesh N r j i →
      literalCriticalExhaustionMesh N r j i ⊆ V := by
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hV t ht
  let L := literalCriticalExhaustionLength r
  let d := Metric.diam (literalCriticalUnitCube N)
  obtain ⟨k,hk⟩ := exists_nat_gt (L*d/ε)
  refine ⟨k,?_⟩
  intro j hj i hti y hy
  have hjR : (k:ℝ)≤(j:ℝ)+1 := (Nat.cast_le.mpr hj).trans (le_add_of_nonneg_right zero_le_one)
  have hjP : (0:ℝ)<(j:ℝ)+1 := by positivity
  have hRate : L*d/((j:ℝ)+1)<ε := by
    apply (div_lt_iff₀ hjP).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hε).mp (hk.trans_le hjR)
  have hDiam : Metric.diam (literalCriticalExhaustionMesh N r j i)<ε := by
    rw [literalCriticalExhaustionMesh,literal_critical_affine_cube_diam,
      abs_of_nonneg (literal_critical_exhaustion_mesh_scale_pos r j).le]
    calc
      _ = L*d/((j:ℝ)+1) := by dsimp only [L,d,literalCriticalExhaustionMeshScale]; rw [div_eq_mul_inv]; ring
      _ < ε := hRate
  apply hBall
  exact (Metric.dist_le_diam_of_mem
    (isCompact_literal_critical_affine_cube N _ _).isBounded hy hti).trans_lt hDiam

end
end CriticalRange
