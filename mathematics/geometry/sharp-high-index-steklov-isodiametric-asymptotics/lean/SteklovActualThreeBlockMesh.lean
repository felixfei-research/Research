import SteklovActualThinFiniteCount
import Mathlib.Data.Fintype.BigOperators

/-!
An actual three-block Steklov mesh. The middle block is an arbitrary
physical interval whose strip profile exceeds its minimum by a given
amount, not a prescribed cell index or an abstract model. Each block
uses the same fixed number of cells, and all three families are assembled
in the genuine body variational form.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace SharpSteklov
namespace DiameterAlignedBody

private def affineGridMap (a b x : ℝ) : ℝ := a+(b-a)*x

private theorem affineGridMap_strictMono {a b : ℝ} (h : a < b) :
    StrictMono (affineGridMap a b) := by
  intro x y hxy
  exact add_lt_add_left (mul_lt_mul_of_pos_left hxy (sub_pos.mpr h)) a

private theorem affineGridMap_zero (a b : ℝ) : affineGridMap a b 0 = a := by
  simp [affineGridMap]

private theorem affineGridMap_one (a b : ℝ) : affineGridMap a b 1 = b := by
  unfold affineGridMap
  ring

private theorem affineGrid_left_right_center {a b : ℝ} (hlab : a < b) (hlen : b-a ≤ 1)
    {m : ℕ} (hm : m ≠ 0) (i : Fin m) :
    let T := affineGridMap a b
    let l := T (diamMeshLeft 0 i)
    let r := T (diamMeshRight 0 i)
    let q := T (diamMeshMid 0 i)
    a ≤ l ∧ l < r ∧ r ≤ b ∧ q ∈ Icc a b ∧
      ∀ x ∈ Icc l r, dist x q ≤ diamMeshStep 0 m/2 := by
  let T := affineGridMap a b
  have hT : StrictMono T := affineGridMap_strictMono hlab
  have h0 : T 0 = a := affineGridMap_zero a b
  have h1 : T 1 = b := affineGridMap_one a b
  have hFields := diamMesh_fields (ε := 0) (by norm_num) hm i
  have hR : diamMeshRight 0 i ≤ 1 := by simpa only [sub_zero] using hFields.2.2.1
  have hQ : diamMeshMid 0 i ∈ Icc (0 : ℝ) 1 := by simpa only [sub_zero] using hFields.2.2.2.1
  have hLeft : a ≤ T (diamMeshLeft 0 i) := by
    simpa only [h0] using hT.monotone hFields.1
  have hRight : T (diamMeshRight 0 i) ≤ b := by
    simpa only [h1] using hT.monotone hR
  have hMidL : a ≤ T (diamMeshMid 0 i) := by
    simpa only [h0] using hT.monotone hQ.1
  have hMidR : T (diamMeshMid 0 i) ≤ b := by
    simpa only [h1] using hT.monotone hQ.2
  refine ⟨hLeft,hT hFields.2.1,hRight,⟨hMidL,hMidR⟩,?_⟩
  intro x hx
  let y := (x-a)/(b-a)
  have hy : T y = x := by
    change a+(b-a)*((x-a)/(b-a)) = x
    have hba : b-a ≠ 0 := sub_ne_zero.mpr hlab.ne.symm
    field_simp [hba] <;> ring
  have hYL : diamMeshLeft 0 i ≤ y := hT.le_iff_le.mp (by rw [hy]; exact hx.1)
  have hYR : y ≤ diamMeshRight 0 i := hT.le_iff_le.mp (by rw [hy]; exact hx.2)
  have hDist := hFields.2.2.2.2 y ⟨hYL,hYR⟩
  have hd : dist (T y) (T (diamMeshMid 0 i)) =
      (b-a)*dist y (diamMeshMid 0 i) := by
    simp only [Real.dist_eq]
    have h : T y-T (diamMeshMid 0 i) = (b-a)*(y-diamMeshMid 0 i) := by
      dsimp [T,affineGridMap]
      ring
    rw [h,abs_mul,abs_of_pos (sub_pos.mpr hlab)]
  rw [← hy,hd]
  have hStep : 0 ≤ diamMeshStep (0 : ℝ) m/2 :=
    div_nonneg (diamMeshStep_positive (by norm_num : (0:ℝ)<1/2) hm).le (by norm_num)
  exact (mul_le_mul_of_nonneg_left hDist (sub_pos.mpr hlab).le).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hlen hStep)

private theorem affineGrid_pairwise {a b : ℝ} (hlab : a < b) {m : ℕ} (hm : m ≠ 0) :
    Pairwise fun i j : Fin m => Disjoint
      (Ioo (affineGridMap a b (diamMeshLeft 0 i)) (affineGridMap a b (diamMeshRight 0 i)))
      (Ioo (affineGridMap a b (diamMeshLeft 0 j)) (affineGridMap a b (diamMeshRight 0 j))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  let y := (x-a)/(b-a)
  have hy : affineGridMap a b y = x := by
    change a+(b-a)*((x-a)/(b-a)) = x
    have hba : b-a ≠ 0 := sub_ne_zero.mpr hlab.ne.symm
    field_simp [hba] <;> ring
  have hT := affineGridMap_strictMono hlab
  have hi' : y ∈ Ioo (diamMeshLeft 0 i) (diamMeshRight 0 i) :=
    ⟨hT.lt_iff_lt.mp (by rw [hy]; exact hi.1),hT.lt_iff_lt.mp (by rw [hy]; exact hi.2)⟩
  have hj' : y ∈ Ioo (diamMeshLeft 0 j) (diamMeshRight 0 j) :=
    ⟨hT.lt_iff_lt.mp (by rw [hy]; exact hj.1),hT.lt_iff_lt.mp (by rw [hy]; exact hj.2)⟩
  exact Set.disjoint_left.mp (diamMesh_pairwise_disjoint (ε := 0) (by norm_num) hm hij) hi' hj'

theorem actual_convex_three_block_profile_excess
    (K : DiameterAlignedBody) {ε η t p q g : ℝ} {m : ℕ}
    (hε : 0 < ε) (hp : ε < p) (hpq : p < q) (hq : q < 1-ε)
    (hm : m ≠ 0) (hη : 0 ≤ η) (hSmall : η ≤ 1/2) (ht : 0 < t)
    (hMesh : (1/(m : ℝ))/ε^2 ≤ η)
    (hThin : ∀ x ∈ Icc (0 : ℝ) 1, 2*K.width x/ε ≤ η)
    (hMiddle : ∀ x ∈ Icc p q,
      stripAlpha+g ≤ stripCountProfile ((t/(1+4*η))*K.cellHalf x)) :
    ∃ W : Submodule ℝ (Plane → ℝ), FiniteDimensional ℝ W ∧
      ((t/(1+4*η))/Real.pi*((1-2*ε)*stripAlpha+(q-p)*g)-6*(m : ℝ)
        ≤ (Module.finrank ℝ W : ℝ)) ∧
      (∀ v ∈ W, EuclideanWeakH1 (interior K.carrier) v ∧
        (∃ L,LipschitzOnWith L v K.carrier)) ∧
      (∀ v ∈ W, v ≠ 0 → K.actualSteklovProbeForm t v < 0) ∧
      (∀ v ∈ W, v ≠ 0 → ¬ v =ᵐ[(volume : Measure Plane).restrict (interior K.carrier)] (fun _ => 0)) := by
  classical
  let a : Fin 3 → ℝ := ![ε,p,q]
  let b : Fin 3 → ℝ := ![p,q,1-ε]
  let l (j : Fin 3 × Fin m) := affineGridMap (a j.1) (b j.1) (diamMeshLeft 0 j.2)
  let r (j : Fin 3 × Fin m) := affineGridMap (a j.1) (b j.1) (diamMeshRight 0 j.2)
  let s (j : Fin 3 × Fin m) := affineGridMap (a j.1) (b j.1) (diamMeshMid 0 j.2)
  let d := diamMeshStep (0 : ℝ) m/2
  let C := (t/(1+4*η))/Real.pi
  let γ (i : Fin 3) := if i=1 then stripAlpha+g else stripAlpha
  have hab (i : Fin 3) : a i < b i := by fin_cases i <;> simp_all [a,b]
  have hLo (i : Fin 3) : ε ≤ a i := by
    fin_cases i <;> simp [a] <;> linarith
  have hUp (i : Fin 3) : b i ≤ 1-ε := by
    fin_cases i <;> simp [b] <;> linarith
  have hLen (i : Fin 3) : b i-a i ≤ 1 := by
    linarith [hLo i,hUp i,hε.le]
  have hOrder (i j : Fin 3) (h : i < j) : b i ≤ a j := by
    have hv : i.val < j.val := h
    clear h
    fin_cases i <;> fin_cases j <;> norm_num at hv
    all_goals simp [a,b] <;> linarith
  have hF (j : Fin 3 × Fin m) : a j.1 ≤ l j ∧ l j < r j ∧ r j ≤ b j.1 ∧
      s j ∈ Icc (a j.1) (b j.1) ∧ ∀ x ∈ Icc (l j) (r j), dist x (s j) ≤ d :=
    affineGrid_left_right_center (hab j.1) (hLen j.1) hm j.2
  have hSep : Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j)) := by
    intro i j hij
    by_cases h : i.1 = j.1
    · have h' : i.2 ≠ j.2 := fun e => hij (Prod.ext h e)
      have hp' := affineGrid_pairwise (hab i.1) hm h'
      have hl : l j = affineGridMap (a i.1) (b i.1) (diamMeshLeft 0 j.2) := by
        simp only [l,h]
      have hr : r j = affineGridMap (a i.1) (b i.1) (diamMeshRight 0 j.2) := by
        simp only [r,h]
      rw [hl,hr]
      exact hp'
    · apply Set.disjoint_left.mpr
      intro x hx hy
      rcases lt_or_gt_of_ne h with h|h
      · have hbound := (hF i).2.2.1.trans ((hOrder i.1 j.1 h).trans (hF j).1)
        exact (lt_irrefl x) ((hx.2.trans_le hbound).trans hy.1)
      · have hbound := (hF j).2.2.1.trans ((hOrder j.1 i.1 h).trans (hF i).1)
        exact (lt_irrefl x) ((hy.2.trans_le hbound).trans hx.1)
  have hsTrim (j : Fin 3 × Fin m) : s j ∈ Icc ε (1-ε) :=
    ⟨(hLo _).trans (hF j).2.2.2.1.1,(hF j).2.2.2.1.2.trans (hUp _)⟩
  have hDist : 2*d/ε^2 ≤ η := by
    change 2*(diamMeshStep 0 m/2)/ε^2 ≤ η
    have he : 2*(diamMeshStep 0 m/2) = 1/(m : ℝ) := by
      unfold diamMeshStep
      ring
    rw [he]
    exact hMesh
  have hd0 : 0 ≤ d :=
    div_nonneg (diamMeshStep_positive (by norm_num : (0:ℝ)<1/2) hm).le (by norm_num)
  obtain ⟨W,hFin,hCount,hAdmiss,hNeg,hQuot⟩ :=
    K.actual_convex_trimmed_cells_D_count l r s hε hd0 hη hSmall ht
      (fun j => (hLo _).trans (hF j).1) (fun j => (hF j).2.1)
      (fun j => (hF j).2.2.1.trans (hUp _)) hsTrim hSep
      (fun j => (hF j).2.2.2.2) hDist hThin
  have hSiz (j : Fin 3 × Fin m) : r j-l j = (b j.1-a j.1)*diamMeshStep 0 m := by
    calc
      _ = (b j.1-a j.1)*(diamMeshRight 0 j.2-diamMeshLeft 0 j.2) := by
        dsimp [r,l,affineGridMap]
        ring
      _ = _ := by rw [diamMeshRight_sub_Left]
  have hC : 0 ≤ C := div_nonneg (div_nonneg ht.le (by linarith)) Real.pi_pos.le
  obtain ⟨u,_,hU,_,hWidths,_,_⟩ := K.width_trimmed_positive_and_lip ε hε
  have hGamma (j : Fin 3 × Fin m) :
      γ j.1 ≤ stripCountProfile ((t/(1+4*η))*K.cellHalf (s j)) := by
    by_cases hj : j.1=1
    · have hS : s j ∈ Icc p q := by
        have h := (hF j).2.2.2.1
        simpa [a,b,hj] using h
      simpa [γ,hj] using hMiddle (s j) hS
    · have hH : 0 < K.cellHalf (s j) :=
        div_pos ((mul_pos hε hU).trans_le (hWidths (s j) (hsTrim j))) (by norm_num)
      simpa [γ,hj] using stripCountProfile_min
        (mul_pos (div_pos ht (by linarith)) hH)
  have hLower : (∑ j : Fin 3 × Fin m,
      ((b j.1-a j.1)*diamMeshStep 0 m*C*γ j.1-2)) ≤ (Module.finrank ℝ W : ℝ) := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => ?_)).trans hCount
    have hP := mul_le_mul_of_nonneg_left (hGamma j)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hab j.1).le)
        (diamMeshStep_positive (by norm_num : (0:ℝ)<1/2) hm).le) hC)
    apply sub_le_sub_right
    refine hP.trans_eq ?_
    rw [hSiz]
    dsimp only [C]
    ring
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hFiber (i : Fin 3) :
      (∑ _j : Fin m, ((b i-a i)*diamMeshStep 0 m*C*γ i-2)) =
        (b i-a i)*C*γ i-2*(m : ℝ) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,diamMeshStep]
    field_simp [hmR] <;> ring
  have hWeight : (∑ j : Fin 3 × Fin m, ((b j.1-a j.1)*diamMeshStep 0 m*C*γ j.1-2)) =
      C*((1-2*ε)*stripAlpha+(q-p)*g)-6*(m : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [hFiber]
    rw [Fin.sum_univ_three]
    have hγ₀ : γ 0 = stripAlpha := if_neg (by decide)
    have hγ₁ : γ 1 = stripAlpha+g := if_pos rfl
    have hγ₂ : γ 2 = stripAlpha := if_neg (by decide)
    rw [hγ₀,hγ₁,hγ₂]
    simp only [show a 0 = ε from rfl,show a 1 = p from rfl,show a 2 = q from rfl,
      show b 0 = p from rfl,show b 1 = q from rfl,show b 2 = 1-ε from rfl]
    ring
  refine ⟨W,hFin,?_,hAdmiss,hNeg,hQuot⟩
  exact hWeight.symm.trans_le hLower

#print axioms actual_convex_three_block_profile_excess

end DiameterAlignedBody
end SharpSteklov
