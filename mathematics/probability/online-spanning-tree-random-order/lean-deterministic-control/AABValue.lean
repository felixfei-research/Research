import AABCompare
open Set Finset MeasureTheory Filter
open scoped NNReal Topology
noncomputable section
namespace OnlineTreeControl

def continuousCosts (K : ℕ) (h M A : ℝ) : Set ℝ :=
  {c | ∃ (u : ℝ → Rates K) (z : ℝ → State K), isControl M u ∧ Solution h u z ∧
    c = actualCost h A u z}
def continuousValue (K : ℕ) (h M A : ℝ) : ℝ := sInf (continuousCosts K h M A)

theorem continuousCosts_valid (K : ℕ) {h M A : ℝ}
    (hh : 0 ≤ h) (hM : 0 ≤ M) (hA : 0 ≤ A) :
    (continuousCosts K h M A).Nonempty ∧ BddBelow (continuousCosts K h M A) := by
  have hzero : isControl M (fun _ : ℝ => (0:Rates K)) :=
    ⟨measurable_const, fun _ => ⟨le_rfl, fun _ => hM⟩⟩
  obtain ⟨z,hz⟩ := actual_control_solution_exists hh hM hzero
  refine ⟨⟨_,_,_,hzero,hz,rfl⟩,⟨0,?_⟩⟩
  rintro c ⟨u,z,hu,hz,rfl⟩
  unfold actualCost terminal
  refine add_nonneg (intervalIntegral.integral_nonneg hh ?_) (mul_nonneg hA ?_)
  · intro t ht
    have hz' := hz.feasible_path t ht
    unfold running
    exact add_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ =>
      div_nonneg (mul_nonneg (pairRate_nonneg hz' i j) (sq_nonneg _)) (by norm_num))
      (sum_nonneg fun i _ => div_nonneg (mul_nonneg (giantRate_nonneg hz' i) (sq_nonneg _)) (by norm_num))
  · exact sum_nonneg fun i _ => (hz.feasible_path h ⟨hh,le_rfl⟩).1 i

def finiteGridCosts (K N Q : ℕ) (dt M A : ℚ) : Finset ℚ :=
  Finset.univ.image (fun w : Grid K N Q => ratMeshCost dt A N (ratGridControl M w))

theorem finiteGridCosts_nonempty (K N Q : ℕ) (dt M A : ℚ) :
    (finiteGridCosts K N Q dt M A).Nonempty :=
  ⟨ratMeshCost dt A N (ratGridControl M (fun _ _ => 0 : Grid K N Q)),
    Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩

def finiteGridValue (K N Q : ℕ) (dt M A : ℚ) : ℚ :=
  (finiteGridCosts K N Q dt M A).min' (finiteGridCosts_nonempty _ _ _ _ _ _)

theorem finiteGridValue_le {K N Q : ℕ} (dt M A : ℚ) (w : Grid K N Q) :
    (finiteGridValue K N Q dt M A:ℝ) ≤
      realMeshCost dt A N (realGridControl (M:ℝ) w) := by
  rw [← realGridControl_cast, ← ratMeshCost_exact]
  exact_mod_cast Finset.min'_le _ _ (Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩)

theorem finiteGridValue_attained (K N Q : ℕ) (dt M A : ℚ) :
    ∃ w : Grid K N Q, (finiteGridValue K N Q dt M A:ℝ) =
      realMeshCost dt A N (realGridControl (M:ℝ) w) := by
  have hm := Finset.min'_mem _ (finiteGridCosts_nonempty K N Q dt M A)
  obtain ⟨w,_,hw⟩ := Finset.mem_image.mp hm
  refine ⟨w,?_⟩
  rw [← realGridControl_cast, ← ratMeshCost_exact]
  exact_mod_cast hw.symm

set_option maxHeartbeats 1500000 in
theorem finite_enclosure_at_mesh (K N Q : ℕ) (dt M A : ℚ)
    (hdt : 0 < dt) (hM : 0 < M) (hA : 0 ≤ A) (hQ : 0 < Q)
    (hc : (dt:ℝ)*((M:ℝ)*(2*(K:ℝ)^3+(K:ℝ)^2)) ≤ 1)
    (L Lc B C : ℝ≥0)
    (hL : LipschitzOnWith L (fun p : State K × Rates K => dynamics p.1 p.2) (block K M))
    (hLc : LipschitzOnWith Lc (fun p : State K × Rates K => running p.1 p.2) (block K M))
    (hB : ∀ p ∈ block K M, ‖dynamics p.1 p.2‖ ≤ B)
    (hC : ∀ p ∈ block K M, |running p.1 p.2| ≤ C) :
    let h := meshTime (dt:ℝ) N
    let E := costErr K A L Lc B dt ((M:ℝ)/Q) h
    (finiteGridValue K N Q dt M A:ℝ)-E ≤ continuousValue K h M A ∧
      continuousValue K h M A ≤ (finiteGridValue K N Q dt M A:ℝ)+E := by
  dsimp only
  let h := meshTime (dt:ℝ) N
  have hdt' : 0 < (dt:ℝ) := by exact_mod_cast hdt
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hA' : 0 ≤ (A:ℝ) := by exact_mod_cast hA
  have hh : 0 ≤ h := by unfold h meshTime; positivity
  let ρ : ℝ := (M:ℝ)/Q
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  let E := costErr K (A:ℝ) L Lc B (dt:ℝ) ρ h
  change (finiteGridValue K N Q dt M A:ℝ)-E ≤ continuousValue K h M A ∧
      continuousValue K h M A ≤ (finiteGridValue K N Q dt M A:ℝ)+E
  obtain ⟨hNE,hBD⟩ := continuousCosts_valid K hh hM'.le hA'
  constructor
  · apply le_csInf hNE
    rintro c ⟨u,z,hu,hz,rfl⟩
    have hav (j : ℕ) : cellAverage (dt:ℝ) u j ∈ Icc 0 (fun _ => (M:ℝ)) :=
      average_admissible hu (by rw [meshTime_succ]; linarith)
    let w : Grid K N Q := floorGrid M hM' _ hav
    let v := realGridControl (M:ℝ) w
    have hv := realGridControl_bounds (M:ℝ) hM'.le hQ w
    have hr (j : ℕ) (hj : j < N) : ‖cellAverage (dt:ℝ) u j-v j‖ ≤ ρ :=
      floorGrid_approx M hM' hQ _ hav j hj
    have hm := (mesh_cost_compare hu hz hv hM'.le hA' hdt' hρ hc rfl L Lc B C hL hLc hB hC hr).1
    have hf := (finiteGridValue_le dt M A w).trans hm
    linarith only [hf]
  · obtain ⟨w,hw⟩ := finiteGridValue_attained K N Q dt M A
    let v := realGridControl (M:ℝ) w
    let u := stepControl (dt:ℝ) v
    have hv := realGridControl_bounds (M:ℝ) hM'.le hQ w
    have hu : isControl (M:ℝ) u := stepControl_admissible hv
    obtain ⟨z,hz⟩ := actual_control_solution_exists hh hM'.le hu
    have hr (j : ℕ) (hj : j < N) : ‖cellAverage (dt:ℝ) u j-v j‖ ≤ ρ := by
      rw [stepControl_cellAverage hdt', sub_self, norm_zero]
      exact hρ
    have hm := (mesh_cost_compare hu hz hv hM'.le hA' hdt' hρ hc rfl L Lc B C hL hLc hB hC hr).2 rfl
    have hi := csInf_le hBD (show actualCost h A u z ∈ continuousCosts K h M A from ⟨u,z,hu,hz,rfl⟩)
    exact hi.trans (hm.trans_eq (by rw [hw]))

#print axioms finite_enclosure_at_mesh
end OnlineTreeControl
