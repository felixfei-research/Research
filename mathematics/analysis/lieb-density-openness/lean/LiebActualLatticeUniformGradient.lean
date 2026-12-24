import LiebActualSmoothLatticePartition

/-! Translation-invariant gradient bound for the actual normalized
smooth lattice. Compactness is used once for the origin cell; exact
integer reindexing makes the bound uniform across all cells. -/
open Set Filter
open scoped Topology BigOperators ENat
namespace LiebFiniteSpinSewing
noncomputable section

def latticeRealCenter {d : ℕ} (z : Fin d→ℤ) : Fin d→ℝ := fun i=>(z i:ℝ)

theorem actual_lattice_raw_translate {d : ℕ} (b : ℝ→ℝ)
    (z w : Fin d→ℤ) (x : Fin d→ℝ) :
    latticeRaw b (z+w) x=latticeRaw b w (x-latticeRealCenter z) := by
  unfold latticeRaw
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  simp [latticeRealCenter]
  ring

theorem actual_lattice_denominator_translate {d : ℕ} (b : ℝ→ℝ)
    (z : Fin d→ℤ) (x : Fin d→ℝ) :
    latticeSquareDenominator b x=latticeSquareDenominator b (x-latticeRealCenter z) := by
  unfold latticeSquareDenominator
  calc
    _ = ∑' w,(latticeRaw b (z+w) x)^2 := by
      symm
      exact (Equiv.addLeft z).tsum_eq (fun w=>(latticeRaw b w x)^2)
    _ = _ := by simp_rw [actual_lattice_raw_translate]

theorem actual_lattice_eta_translate {d : ℕ} (b : ℝ→ℝ)
    (z : Fin d→ℤ) (x : Fin d→ℝ) :
    latticeEta b z x=latticeEta b (0 : Fin d→ℤ) (x-latticeRealCenter z) := by
  unfold latticeEta
  have h := actual_lattice_raw_translate b z (0 : Fin d→ℤ) x
  rw [add_zero] at h
  rw [h,actual_lattice_denominator_translate b z x]

theorem actual_lattice_eta_fderiv_translate {d : ℕ}
    (z : Fin d→ℤ) (x : Fin d→ℝ) :
    fderiv ℝ (latticeEta actualLatticeBump z) x =
      fderiv ℝ (latticeEta actualLatticeBump (0 : Fin d→ℤ)) (x-latticeRealCenter z) := by
  have hSmooth := (actual_smooth_lattice_partition x).1 (0 : Fin d→ℤ)
  have hEq : latticeEta actualLatticeBump z =
      latticeEta actualLatticeBump (0 : Fin d→ℤ) ∘ (fun x=>x-latticeRealCenter z) :=
    funext (actual_lattice_eta_translate actualLatticeBump z)
  have ht : HasFDerivAt (fun x : Fin d→ℝ=>x-latticeRealCenter z)
      (ContinuousLinearMap.id ℝ (Fin d→ℝ)) x := by
    exact (hasFDerivAt_id x).sub_const (latticeRealCenter z)
  have hF := (hSmooth.differentiable (by norm_num) (x-latticeRealCenter z)).hasFDerivAt
  have h := hF.comp x ht
  rw [hEq,h.fderiv,ContinuousLinearMap.comp_id]

theorem actual_lattice_eta_zero_outside_cell {d : ℕ}
    (z : Fin d→ℤ) (x : Fin d→ℝ) (i : Fin d) (hi : 2≤|x i-(z i:ℝ)|) :
    latticeEta actualLatticeBump z x=0 ∧ fderiv ℝ (latticeEta actualLatticeBump z) x=0 := by
  obtain ⟨hB,hOne,hZero,hSmooth⟩ := actual_lattice_bump_properties
  have hz : latticeRaw actualLatticeBump z x=0 := Finset.prod_eq_zero (Finset.mem_univ i) (hZero _ hi)
  have hEta : latticeEta actualLatticeBump z x=0 := by simp [latticeEta,hz]
  have hmin : IsLocalMin (latticeEta actualLatticeBump z) x := by
    apply IsMinOn.isLocalMin (s:=Set.univ) _ (by simp)
    intro y hy
    rw [hEta]
    exact (actual_smooth_lattice_partition y).2.1 z
  exact ⟨hEta,hmin.fderiv_eq_zero⟩

theorem actual_lattice_uniform_fderiv_bound (d : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (z : Fin d→ℤ) (x : Fin d→ℝ),
      ‖fderiv ℝ (latticeEta actualLatticeBump z) x‖≤C := by
  let T : Set (Fin d→ℝ) := Set.univ.pi (fun _=>Set.Icc (-2:ℝ) 2)
  have hT : IsCompact T := isCompact_univ_pi (fun _=>isCompact_Icc)
  have h0 : (0 : Fin d→ℝ)∈T := by
    intro i _
    exact ⟨by norm_num,by norm_num⟩
  have hC : Continuous (fun x : Fin d→ℝ=>‖fderiv ℝ (latticeEta actualLatticeBump (0 : Fin d→ℤ)) x‖) :=
    (((actual_smooth_lattice_partition (0 : Fin d→ℝ)).1 0).continuous_fderiv (by norm_num)).norm
  obtain ⟨t,ht,hmax⟩ := hT.exists_isMaxOn ⟨0,h0⟩ hC.continuousOn
  let C := ‖fderiv ℝ (latticeEta actualLatticeBump (0 : Fin d→ℤ)) t‖
  refine ⟨C,norm_nonneg _,?_⟩
  intro z x
  rw [actual_lattice_eta_fderiv_translate]
  let y := x-latticeRealCenter z
  by_cases hy : y∈T
  · exact hmax hy
  · have hex : ∃ i : Fin d,2≤|y i| := by
      by_contra h
      push_neg at h
      apply hy
      intro i _
      have hh := abs_lt.mp (h i)
      exact ⟨hh.1.le,hh.2.le⟩
    obtain ⟨i,hi⟩ := hex
    have hj : 2≤|y i-((0:Fin d→ℤ) i:ℝ)| := by simpa using hi
    rw [(actual_lattice_eta_zero_outside_cell 0 y i hj).2,norm_zero]
    exact norm_nonneg _

theorem actual_lattice_uniform_gradient_sum (d : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (x : Fin d→ℝ) (A : Finset (Fin d→ℤ)),
      (∑ z∈A,‖fderiv ℝ (latticeEta actualLatticeBump z) x‖^2)≤C := by
  classical
  obtain ⟨K,hK,hBound⟩ := actual_lattice_uniform_fderiv_bound d
  refine ⟨(7:ℝ)^d*K^2,by positivity,?_⟩
  intro x A
  have hZ (z) (hz : z∈A\latticeLocalBox x) : ‖fderiv ℝ (latticeEta actualLatticeBump z) x‖^2=0 := by
    rw [(actual_smooth_lattice_partition x).2.2.2.2 z (Finset.mem_sdiff.mp hz).2 |>.2,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0)]
  have he := Finset.sum_inter_add_sum_diff A (latticeLocalBox x)
    (fun z=>‖fderiv ℝ (latticeEta actualLatticeBump z) x‖^2)
  rw [Finset.sum_eq_zero hZ,add_zero] at he
  rw [←he]
  calc
    _ ≤ ∑ z∈A∩latticeLocalBox x,K^2 := Finset.sum_le_sum (fun z _=>(sq_le_sq₀ (norm_nonneg _) hK).mpr (hBound z x))
    _ = ((A∩latticeLocalBox x).card:ℝ)*K^2 := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans (actual_lattice_box_card x)) (sq_nonneg _)

#print axioms actual_lattice_raw_translate
#print axioms actual_lattice_denominator_translate
#print axioms actual_lattice_eta_translate
#print axioms actual_lattice_eta_fderiv_translate
#print axioms actual_lattice_eta_zero_outside_cell
#print axioms actual_lattice_uniform_fderiv_bound
#print axioms actual_lattice_uniform_gradient_sum
end
end LiebFiniteSpinSewing
