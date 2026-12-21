import SteklovActualCellAssembly
import SteklovStripProfileMinimum

/-!
The genuine finite uniform mesh of an epsilon-trimmed convex diameter.
Each local reference height comes from the body's vertical section at
the actual cell midpoint. The full negative space has the finite-mesh
sum lower bound required in the sharp collapse argument.
-/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology BigOperators NNReal

namespace SharpSteklov
namespace DiameterAlignedBody

variable (K : DiameterAlignedBody)

theorem actual_convex_trimmed_cells_D_count
    {ι : Type*} [Fintype ι] (l r q : ι → ℝ) {ε δ η t : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hSmall : η ≤ 1/2) (ht : 0 < t)
    (hL : ∀ i, ε ≤ l i) (hI : ∀ i, l i < r i) (hR : ∀ i, r i ≤ 1-ε)
    (hq : ∀ i, q i ∈ Icc ε (1-ε))
    (hD : Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j)))
    (hDist : ∀ i x, x ∈ Icc (l i) (r i) → dist x (q i) ≤ δ)
    (hEtaScale : 2*δ/ε^2 ≤ η)
    (hThin : ∀ x ∈ Icc (0 : ℝ) 1, 2*K.width x/ε ≤ η) :
    ∃ W : Submodule ℝ (Plane → ℝ), FiniteDimensional ℝ W ∧
      ((∑ i, ((r i-l i)*(t/(1+4*η))/Real.pi*
        stripCountProfile ((t/(1+4*η))*K.cellHalf (q i))-2)) ≤
        (Module.finrank ℝ W : ℝ)) ∧
      (∀ v ∈ W, EuclideanWeakH1 (interior K.carrier) v ∧
        (∃ L,LipschitzOnWith L v K.carrier)) ∧
      (∀ v ∈ W, v ≠ 0 → K.actualSteklovProbeForm t v < 0) ∧
      (∀ v ∈ W, v ≠ 0 → ¬ v =ᵐ[(volume : Measure Plane).restrict (interior K.carrier)] (fun _ => 0)) := by
  classical
  have hCells (i : ι) := K.actual_convex_trimmed_cell_D_count hε hδ hη hSmall ht
    (hI i) (hL i) (hR i) (hq i) (hDist i) hEtaScale hThin
  choose V hV hLocal hA hNeg hT using hCells
  obtain ⟨W,hFin,hCount,hAdmissible,hF,hAE⟩ := K.actual_convex_disjoint_D_trial_assembly l r
    t V hV hD hA hNeg hT
  refine ⟨W,hFin,?_,hAdmissible,hF,hAE⟩
  rw [hCount,Nat.cast_sum]
  exact Finset.sum_le_sum fun i _ => hLocal i

def diamMeshStep (ε : ℝ) (m : ℕ) : ℝ := (1-2*ε)/(m : ℝ)
def diamMeshLeft (ε : ℝ) {m : ℕ} (i : Fin m) : ℝ := ε + (i.val : ℝ)*diamMeshStep ε m
def diamMeshRight (ε : ℝ) {m : ℕ} (i : Fin m) : ℝ := ε + ((i.val : ℝ)+1)*diamMeshStep ε m
def diamMeshMid (ε : ℝ) {m : ℕ} (i : Fin m) : ℝ := ε + ((i.val : ℝ)+1/2)*diamMeshStep ε m

theorem diamMeshStep_positive {ε : ℝ} {m : ℕ} (hε : ε < 1/2) (hm : m ≠ 0) :
    0 < diamMeshStep ε m := by
  unfold diamMeshStep
  exact div_pos (by linarith) (by exact_mod_cast Nat.pos_of_ne_zero hm)

theorem diamMeshRight_sub_Left (ε : ℝ) {m : ℕ} (i : Fin m) :
    diamMeshRight ε i-diamMeshLeft ε i = diamMeshStep ε m := by
  unfold diamMeshRight diamMeshLeft
  ring

theorem diamMesh_fields {ε : ℝ} {m : ℕ} (hε : ε < 1/2) (hm : m ≠ 0) (i : Fin m) :
    ε ≤ diamMeshLeft ε i ∧ diamMeshLeft ε i < diamMeshRight ε i ∧
      diamMeshRight ε i ≤ 1-ε ∧ diamMeshMid ε i ∈ Icc ε (1-ε) ∧
      ∀ x ∈ Icc (diamMeshLeft ε i) (diamMeshRight ε i), dist x (diamMeshMid ε i) ≤ diamMeshStep ε m/2 := by
  let L := diamMeshStep ε m
  have hL : 0 < L := diamMeshStep_positive hε hm
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hML : (m : ℝ)*L = 1-2*ε := by dsimp [L,diamMeshStep]; field_simp [hmR]
  have hI0 : 0 ≤ (i.val : ℝ) := by positivity
  have hI1 : (i.val : ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hLeft : ε ≤ diamMeshLeft ε i := by
    unfold diamMeshLeft
    exact le_add_of_nonneg_right (mul_nonneg hI0 hL.le)
  have hLt : diamMeshLeft ε i < diamMeshRight ε i := by
    rw [← sub_pos,diamMeshRight_sub_Left]
    exact hL
  have hRight : diamMeshRight ε i ≤ 1-ε := by
    unfold diamMeshRight
    have hMul := mul_le_mul_of_nonneg_right hI1 hL.le
    linarith
  have hMl : diamMeshLeft ε i ≤ diamMeshMid ε i := by
    dsimp [diamMeshLeft,diamMeshMid]
    nlinarith
  have hMr : diamMeshMid ε i ≤ diamMeshRight ε i := by
    dsimp [diamMeshRight,diamMeshMid]
    nlinarith
  refine ⟨hLeft,hLt,hRight,⟨hLeft.trans hMl,hMr.trans hRight⟩,?_⟩
  intro x hx
  rw [Real.dist_eq]
  apply abs_le.mpr
  have hl : ε+(i.val : ℝ)*L ≤ x := hx.1
  have hr : x ≤ ε+((i.val : ℝ)+1)*L := hx.2
  change -(L/2) ≤ x-(ε+((i.val : ℝ)+1/2)*L) ∧
    x-(ε+((i.val : ℝ)+1/2)*L) ≤ L/2
  constructor <;> nlinarith [hl,hr]

theorem diamMesh_pairwise_disjoint {ε : ℝ} {m : ℕ} (hε : ε < 1/2) (hm : m ≠ 0) :
    Pairwise fun i j : Fin m =>
      Disjoint (Ioo (diamMeshLeft ε i) (diamMeshRight ε i))
        (Ioo (diamMeshLeft ε j) (diamMeshRight ε j)) := by
  have hStep := diamMeshStep_positive hε hm
  have hOrder (i j : Fin m) (hij : i.val < j.val) :
      diamMeshRight ε i ≤ diamMeshLeft ε j := by
    have he : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
    exact add_le_add_left (mul_le_mul_of_nonneg_right he hStep.le) _
  intro i j hn
  have hNe : i.val ≠ j.val := fun e => hn (Fin.ext e)
  rcases lt_or_gt_of_ne hNe with h|h
  · exact Set.disjoint_left.mpr fun x xi xj => (lt_irrefl x) ((xi.2.trans_le (hOrder i j h)).trans xj.1)
  · exact Set.disjoint_left.mpr fun x xi xj => (lt_irrefl x) ((xj.2.trans_le (hOrder j i h)).trans xi.1)

theorem actual_convex_uniform_mesh_D_count {ε η t : ℝ} {m : ℕ}
    (hε : 0 < ε) (hε' : ε < 1/2) (hm : m ≠ 0)
    (hη : 0 ≤ η) (hSmall : η ≤ 1/2) (ht : 0 < t)
    (hMesh : diamMeshStep ε m/ε^2 ≤ η)
    (hThin : ∀ x ∈ Icc (0 : ℝ) 1, 2*K.width x/ε ≤ η) :
    ∃ W : Submodule ℝ (Plane → ℝ), FiniteDimensional ℝ W ∧
      ((∑ i : Fin m, (diamMeshStep ε m*(t/(1+4*η))/Real.pi*
        stripCountProfile ((t/(1+4*η))*K.cellHalf (diamMeshMid ε i))-2)) ≤
          (Module.finrank ℝ W : ℝ)) ∧
      ((1-2*ε)*(t/(1+4*η))/Real.pi*stripAlpha-2*(m : ℝ) ≤ (Module.finrank ℝ W : ℝ)) ∧
      (∀ v ∈ W, EuclideanWeakH1 (interior K.carrier) v ∧
        (∃ L,LipschitzOnWith L v K.carrier)) ∧
      (∀ v ∈ W, v ≠ 0 → K.actualSteklovProbeForm t v < 0) ∧
      (∀ v ∈ W, v ≠ 0 → ¬ v =ᵐ[(volume : Measure Plane).restrict (interior K.carrier)] (fun _ => 0)) := by
  have hFields (i : Fin m) := diamMesh_fields hε' hm i
  have hStep := diamMeshStep_positive hε' hm
  have hEta : 2*(diamMeshStep ε m/2)/ε^2 ≤ η := by
    rw [show 2*(diamMeshStep ε m/2)/ε^2 = diamMeshStep ε m/ε^2 by ring]
    exact hMesh
  obtain ⟨W,hFin,hCnt,hA,hNeg,hAe⟩ := K.actual_convex_trimmed_cells_D_count
    (diamMeshLeft ε) (diamMeshRight ε) (diamMeshMid ε)
    hε (div_nonneg hStep.le (by norm_num)) hη hSmall ht
    (fun i => (hFields i).1) (fun i => (hFields i).2.1) (fun i => (hFields i).2.2.1)
    (fun i => (hFields i).2.2.2.1) (diamMesh_pairwise_disjoint hε' hm)
    (fun i => (hFields i).2.2.2.2) hEta hThin
  simp only [diamMeshRight_sub_Left] at hCnt
  refine ⟨W,hFin,hCnt,?_,hA,hNeg,hAe⟩
  obtain ⟨_,_,hMaxW,_,hWidth,_,_⟩ := K.width_trimmed_positive_and_lip ε hε
  have hPos : 0 < t/(1+4*η) := div_pos ht (by linarith)
  have hH (i : Fin m) : 0 < K.cellHalf (diamMeshMid ε i) :=
    div_pos ((mul_pos hε hMaxW).trans_le (hWidth _ (hFields i).2.2.2.1)) (by norm_num)
  have hSum : (∑ _i : Fin m, (diamMeshStep ε m*(t/(1+4*η))/Real.pi*stripAlpha-2)) =
      (1-2*ε)*(t/(1+4*η))/Real.pi*stripAlpha-2*(m : ℝ) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold diamMeshStep
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    field_simp [hmR] <;> ring
  rw [← hSum]
  calc
    _ ≤ ∑ i : Fin m, (diamMeshStep ε m*(t/(1+4*η))/Real.pi*
        stripCountProfile ((t/(1+4*η))*K.cellHalf (diamMeshMid ε i))-2) := by
      apply Finset.sum_le_sum
      intro i _
      exact sub_le_sub_right
        (mul_le_mul_of_nonneg_left (stripCountProfile_min (mul_pos hPos (hH i)))
          (div_nonneg (mul_nonneg hStep.le hPos.le) Real.pi_pos.le)) 2
    _ ≤ _ := hCnt

#print axioms actual_convex_trimmed_cells_D_count
#print axioms actual_convex_uniform_mesh_D_count

end DiameterAlignedBody
end SharpSteklov
