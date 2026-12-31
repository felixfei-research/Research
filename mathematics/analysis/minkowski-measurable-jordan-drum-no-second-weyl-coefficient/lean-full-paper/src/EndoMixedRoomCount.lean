import EndoMixedRoomAdmissible
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem endo_admissible_zero {a b E : ℝ} (W : Set (ℝ×ℝ)) :
    Admissible (endoH1Mass a b) (endoH1Grad a b) (endoH1Trace a b) W E 0 := by
  refine ⟨Fin.elim0,?_,fun i=>Fin.elim0 i,fun c=>?_⟩
  · rw [orthonormal_iff_ite]
    intro i; exact Fin.elim0 i
  · simp

theorem endo_admissible_down {a b E : ℝ} {W : Set (ℝ×ℝ)} {d e : ℕ} (hde : d≤e)
    (H : Admissible (endoH1Mass a b) (endoH1Grad a b) (endoH1Trace a b) W E e) :
    Admissible (endoH1Mass a b) (endoH1Grad a b) (endoH1Trace a b) W E d := by
  obtain ⟨u,hO,hT,hE⟩:=H
  let i : Fin d ↪ Fin e := ⟨Fin.castLE hde,Fin.castLE_injective hde⟩
  refine ⟨u∘i,hO.comp i i.injective,fun j=>hT (i j),fun c=>?_⟩
  classical
  let c' : Fin e→ℝ := fun j=>if hj:j.val<d then c ⟨j.val,hj⟩ else 0
  have hc (j : Fin d) : c' (i j)=c j := by
    simp [c',i,j.isLt]
  have hz (j : Fin e) (hj : j∉Finset.univ.map i) : c' j=0 := by
    have H : ¬j.val<d := by
      intro h
      apply hj
      exact Finset.mem_map.mpr ⟨⟨j.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩
    simp [c',H]
  have HS : (∑ j : Fin e,c' j • u j) = ∑ j : Fin d,c j • u (i j) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map i)) (fun j _ hj=>by rw [hz j hj,zero_smul])]
    rw [Finset.sum_map]
    simp_rw [hc]
  have HC : (∑ j : Fin e,(c' j)^2) = ∑ j : Fin d,(c j)^2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map i)) (fun j _ hj=>by rw [hz j hj];norm_num)]
    rw [Finset.sum_map]
    simp_rw [hc]
  simpa only [HS,HC,Function.comp_apply] using hE c'

open Classical in
def endoMixedCount (a b E : ℝ) (W : Set (ℝ×ℝ)) : ℕ :=
  Nat.findGreatest (fun d=>Admissible (endoH1Mass a b) (endoH1Grad a b) (endoH1Trace a b) W E d)
    (endoModeFinset a b false false E).card

theorem endo_mixed_count_exact {a b E : ℝ} (ha : 0<a) (hb : 0<b) (W : Set (ℝ×ℝ)) (d : ℕ) :
    d≤endoMixedCount a b E W ↔
    Admissible (endoH1Mass a b) (endoH1Grad a b) (endoH1Trace a b) W E d := by
  classical
  constructor
  · intro h
    apply endo_admissible_down h
    apply Nat.findGreatest_spec (Nat.zero_le _)
    exact endo_admissible_zero W
  · intro h
    apply Nat.le_findGreatest (endo_rect_window_neumann_bound ha hb W d h) h

theorem endo_mixed_count_neumann {a b E : ℝ} (W : Set (ℝ×ℝ)) :
    endoMixedCount a b E W≤(endoModeFinset a b false false E).card := by
  classical
  exact Nat.findGreatest_le _

#print axioms endo_admissible_down
#print axioms endo_mixed_count_exact
#print axioms endo_mixed_count_neumann
end EndoConnected
