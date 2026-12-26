import NeutralFrohlichActualMovingLongSum

/-! Actual coordinate-path Lipschitz bounds for the true minimum
of distinct pair distances and capped radius; in particular every
existing coordinate derivative obeys the sharp 1/4 scale. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace NeutralFrohlichGram
open NeutralFrohlichSplit
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

def particleCoordinateMove (X:ι→PhysSpace) (i:ι) (u:PhysSpace) (t:ℝ):ι→PhysSpace :=
  Function.update X i (X i+t • u)

lemma actual_moving_pair_distance_lipschitz (X:ι→PhysSpace) (i j k:ι) (hjk:j≠k)
    (u:PhysSpace) (s t:ℝ):
    |dist (particleCoordinateMove X i u s j) (particleCoordinateMove X i u s k)-
      dist (particleCoordinateMove X i u t j) (particleCoordinateMove X i u t k)|≤‖u‖*|s-t| := by
  have he : dist (X i+s • u) (X i+t • u)=‖u‖*|s-t| := by
    rw [dist_eq_norm,show X i+s • u-(X i+t • u)=(s-t) • u by rw [sub_smul];abel,
      norm_smul,Real.norm_eq_abs,mul_comm]
  by_cases hj:j=i
  · subst j
    unfold particleCoordinateMove
    simp only [Function.update_self,Function.update_of_ne (Ne.symm hjk)]
    exact (abs_dist_sub_le _ _ _).trans_eq he
  by_cases hk:k=i
  · subst k
    unfold particleCoordinateMove
    simp only [Function.update_self,Function.update_of_ne hj]
    rw [dist_comm (X j) (X i+s • u),dist_comm (X j) (X i+t • u)]
    exact (abs_dist_sub_le _ _ _).trans_eq he
  · unfold particleCoordinateMove
    simp [Function.update_of_ne hj,Function.update_of_ne hk]
    positivity

lemma actual_nearest_exists (X:ι→PhysSpace)(j:ι):
    ∃ k≠j,nearestSeparation X j=dist (X j) (X k) := by
  have hn:(Finset.univ.erase j : Finset ι).Nonempty:=by
    obtain ⟨k,hk⟩:=exists_ne j
    exact ⟨k,Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩⟩
  obtain ⟨k,hk,he⟩:=Finset.exists_mem_eq_inf' hn (fun k=>dist (X j) (X k))
  exact ⟨k,(Finset.mem_erase.mp hk).1,he⟩

lemma actual_nearest_le_pair (X:ι→PhysSpace)(j k:ι)(hjk:k≠j):nearestSeparation X j≤dist (X j) (X k) :=
  Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hjk,Finset.mem_univ _⟩)

theorem actual_nearest_coordinate_lipschitz (X:ι→PhysSpace)(i j:ι) (u:PhysSpace)(s t:ℝ):
    |nearestSeparation (particleCoordinateMove X i u s) j-
      nearestSeparation (particleCoordinateMove X i u t) j|≤‖u‖*|s-t| := by
  let A:=particleCoordinateMove X i u s
  let B:=particleCoordinateMove X i u t
  obtain ⟨k,hk,hA⟩:=actual_nearest_exists A j
  obtain ⟨m,hm,hB⟩:=actual_nearest_exists B j
  have h1:=actual_moving_pair_distance_lipschitz X i j k hk.symm u s t
  have h2:=actual_moving_pair_distance_lipschitz X i j m hm.symm u s t
  change |dist (A j) (A k)-dist (B j) (B k)|≤‖u‖*|s-t| at h1
  change |dist (A j) (A m)-dist (B j) (B m)|≤‖u‖*|s-t| at h2
  change |nearestSeparation A j-nearestSeparation B j|≤_
  apply abs_le.mpr
  constructor
  · have h:=actual_nearest_le_pair B j k hk
    linarith only [hA,h,(abs_le.mp h1).1]
  · have h:=actual_nearest_le_pair A j m hm
    linarith only [hB,h,(abs_le.mp h2).2]

def actualRadiusPath (X:ι→PhysSpace)(i j:ι)(u:PhysSpace)(c0 α t:ℝ):ℝ :=
  localRadius c0 α (nearestSeparation (particleCoordinateMove X i u t) j)

theorem actual_radius_coordinate_lipschitz (X:ι→PhysSpace)(i j:ι)(u:PhysSpace)(c0 α s t:ℝ):
    |actualRadiusPath X i j u c0 α s-actualRadiusPath X i j u c0 α t|≤
      (‖u‖/4)*|s-t| := by
  have h:=actual_nearest_coordinate_lipschitz X i j u s t
  unfold actualRadiusPath localRadius
  have ht: |min (globalRadius c0 α) (nearestSeparation (particleCoordinateMove X i u s) j/4)-
      min (globalRadius c0 α) (nearestSeparation (particleCoordinateMove X i u t) j/4)|≤
      |nearestSeparation (particleCoordinateMove X i u s) j/4-
        nearestSeparation (particleCoordinateMove X i u t) j/4| := by
    have h0:=abs_min_sub_min_le_max (globalRadius c0 α) (nearestSeparation (particleCoordinateMove X i u s) j/4)
      (globalRadius c0 α) (nearestSeparation (particleCoordinateMove X i u t) j/4)
    rw [sub_self,abs_zero,max_eq_right (abs_nonneg (nearestSeparation (particleCoordinateMove X i u s) j/4-
      nearestSeparation (particleCoordinateMove X i u t) j/4))] at h0
    exact h0
  refine ht.trans ?_
  rw [←sub_div,abs_div,abs_of_nonneg (by norm_num : 0≤(4:ℝ))]
  linarith only [h]

theorem actual_radius_path_has_deriv_bound (X:ι→PhysSpace)(i j:ι)(u:PhysSpace)(c0 α t d:ℝ)
    (hd:HasDerivAt (actualRadiusPath X i j u c0 α) d t):
    |d|≤‖u‖/4 := by
  have h:=norm_deriv_le_of_lip' (f:=actualRadiusPath X i j u c0 α) (x₀:=t)
    (by positivity : 0≤‖u‖/4) (Eventually.of_forall fun s=>by
      simpa only [Real.norm_eq_abs] using actual_radius_coordinate_lipschitz X i j u c0 α s t)
  rwa [hd.deriv,Real.norm_eq_abs] at h

theorem actual_radius_basis_path_has_deriv_bound (X:ι→PhysSpace)(i j:ι)(l:Fin 3)(c0 α t d:ℝ)
    (hd:HasDerivAt (actualRadiusPath X i j (physBasis l) c0 α) d t):
    |d|≤1/4:=by
  simpa [physBasis.orthonormal.norm_eq_one l] using actual_radius_path_has_deriv_bound X i j (physBasis l) c0 α t d hd

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_nearest_coordinate_lipschitz
#print axioms NeutralFrohlichGram.actual_radius_coordinate_lipschitz
#print axioms NeutralFrohlichGram.actual_radius_basis_path_has_deriv_bound
