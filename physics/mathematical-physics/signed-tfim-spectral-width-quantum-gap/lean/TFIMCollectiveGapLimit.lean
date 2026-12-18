import TFIMCollectiveSharp

namespace SignedTFIM
open scoped Matrix Topology
open Filter

theorem matrix_has_minimal_eigen_index {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (H : Matrix S S ℝ) (hH : H.IsHermitian) : ∃ i, ∀ k, hH.eigenvalues i ≤ hH.eigenvalues k := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  exact ⟨i,fun k => hi k (Finset.mem_univ _)⟩

/-- Second minus first eigenvalue, counting multiplicity in the full matrix. -/
noncomputable def matrixFullGap {S : Type*} [Fintype S] [DecidableEq S] [Nontrivial S]
    (H : Matrix S S ℝ) (hH : H.IsHermitian) : ℝ := by
  let i := (matrix_has_minimal_eigen_index H hH).choose
  let s := Finset.univ.erase i
  have hs : s.Nonempty := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩
  exact (s.image hH.eigenvalues).min' (hs.image _) - hH.eigenvalues i

theorem matrixFullGap_lower {S : Type*} [Fintype S] [DecidableEq S] [Nontrivial S]
    (H : Matrix S S ℝ) (hH : H.IsHermitian) (c : ℝ)
    (hc : ∀ i, (∀ k, hH.eigenvalues i ≤ hH.eigenvalues k) →
      ∀ j ≠ i, c ≤ hH.eigenvalues j - hH.eigenvalues i) : c ≤ matrixFullGap H hH := by
  let i := (matrix_has_minimal_eigen_index H hH).choose
  have hi : ∀ k, hH.eigenvalues i ≤ hH.eigenvalues k := (matrix_has_minimal_eigen_index H hH).choose_spec
  unfold matrixFullGap
  dsimp only
  apply (le_sub_iff_add_le).mpr
  apply Finset.le_min'
  intro y hy
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  exact (le_sub_iff_add_le).mp (hc i hi j (Finset.mem_erase.mp hj).1)

theorem matrixFullGap_upper {S : Type*} [Fintype S] [DecidableEq S] [Nontrivial S]
    (H : Matrix S S ℝ) (hH : H.IsHermitian) (c : ℝ)
    (hc : ∀ i, (∀ k, hH.eigenvalues i ≤ hH.eigenvalues k) →
      ∃ j ≠ i, hH.eigenvalues j - hH.eigenvalues i ≤ c) : matrixFullGap H hH ≤ c := by
  let i := (matrix_has_minimal_eigen_index H hH).choose
  have hi : ∀ k, hH.eigenvalues i ≤ hH.eigenvalues k := (matrix_has_minimal_eigen_index H hH).choose_spec
  obtain ⟨j,hji,hj⟩ := hc i hi
  unfold matrixFullGap
  dsimp only
  apply (sub_le_iff_le_add).mpr
  have hmem : hH.eigenvalues j ∈ (Finset.univ.erase i).image hH.eigenvalues :=
    Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩,rfl⟩
  exact (Finset.min'_le _ _ hmem).trans ((sub_le_iff_le_add).mp hj)

noncomputable def collectiveFullGap (η w : ℝ) (N : ℕ) : ℝ := by
  by_cases hN : N=0
  · exact 0
  · haveI : Nonempty (Fin N) := ⟨⟨0,Nat.pos_of_ne_zero hN⟩⟩
    exact matrixFullGap _ (tfimMatrix_hermitian (collectiveInteraction (Fin N) w) (fun _=>0) (fun _=>η))

theorem collectiveFullGap_subcritical_limit (η w : ℝ) (hη : 0 < η) (hw : 0 ≤ w)
    (hwη : w < η) :
    Tendsto (collectiveFullGap η w) atTop (𝓝 (2*Real.sqrt (η*(η-w)))) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have hS := collective_subcritical_gap_sharp η w 1 hη hw hwη zero_lt_one
    filter_upwards [eventually_ge_atTop 2,hS] with N hN hSN
    haveI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
    rw [show collectiveFullGap η w N =
      matrixFullGap _ (tfimMatrix_hermitian (collectiveInteraction (Fin N) w) (fun _=>0) (fun _=>η)) from
        by unfold collectiveFullGap; split <;> (first | omega | rfl)]
    exact ha.trans_le (matrixFullGap_lower _ _ _ (fun i hi => (hSN i hi).1))
  · intro a ha
    let ε := (a-2*Real.sqrt (η*(η-w)))/2
    have hε : 0<ε := by unfold ε; linarith
    have hS := collective_subcritical_gap_sharp η w ε hη hw hwη hε
    filter_upwards [eventually_ge_atTop 2,hS] with N hN hSN
    haveI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
    rw [show collectiveFullGap η w N =
      matrixFullGap _ (tfimMatrix_hermitian (collectiveInteraction (Fin N) w) (fun _=>0) (fun _=>η)) from
        by unfold collectiveFullGap; split <;> (first | omega | rfl)]
    exact (matrixFullGap_upper _ _ _ (fun i hi => (hSN i hi).2)).trans_lt (by unfold ε; linarith)

theorem collectiveFullGap_critical_limit (η : ℝ) (hη : 0 < η) :
    Tendsto (collectiveFullGap η η) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 1] with N hN
    haveI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
    rw [show collectiveFullGap η η N =
      matrixFullGap _ (tfimMatrix_hermitian (collectiveInteraction (Fin N) η) (fun _=>0) (fun _=>η)) from
        by unfold collectiveFullGap; split <;> (first | omega | rfl)]
    exact ha.trans_le (matrixFullGap_lower _ _ _ (fun i hi j _ => sub_nonneg.mpr (hi j)))
  · intro a ha
    have hS := collective_critical_gap_upper η (a/2) hη (by linarith)
    filter_upwards [eventually_ge_atTop 1,hS] with N hN hSN
    haveI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
    rw [show collectiveFullGap η η N =
      matrixFullGap _ (tfimMatrix_hermitian (collectiveInteraction (Fin N) η) (fun _=>0) (fun _=>η)) from
        by unfold collectiveFullGap; split <;> (first | omega | rfl)]
    exact (matrixFullGap_upper _ _ _ hSN).trans_lt (by linarith)

#print axioms collectiveFullGap_subcritical_limit
#print axioms collectiveFullGap_critical_limit
end SignedTFIM
