import EndoActualDirichletMass
open Set Filter MeasureTheory EndoJordan
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem endo_global_admissible_zero (B : Submodule ℝ GradGraph) (E : ℝ) :
    TraceFormAdmissible B E 0 := by
  refine ⟨Fin.elim0,fun i=>Fin.elim0 i,?_,fun c=>?_⟩
  · rw [orthonormal_iff_ite];exact fun i=>Fin.elim0 i
  · simp

theorem endo_global_admissible_down {B : Submodule ℝ GradGraph} {E : ℝ} {d e : ℕ} (hde : d≤e)
    (H : TraceFormAdmissible B E e) : TraceFormAdmissible B E d := by
  obtain ⟨u,hu,hO,hE⟩:=H
  let i : Fin d↪Fin e := ⟨Fin.castLE hde,Fin.castLE_injective hde⟩
  refine ⟨u∘i,fun j=>hu (i j),hO.comp i i.injective,fun c=>?_⟩
  classical
  let c' : Fin e→ℝ := fun j=>if hj:j.val<d then c ⟨j.val,hj⟩ else 0
  have hc (j : Fin d) : c' (i j)=c j := by simp [c',i,j.isLt]
  have hz (j : Fin e) (hj : j∉Finset.univ.map i) : c' j=0 := by
    have H : ¬j.val<d := by
      intro h
      apply hj
      exact Finset.mem_map.mpr ⟨⟨j.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩
    simp [c',H]
  have HS : (∑ j : Fin e,c' j • (u j).2) = ∑ j : Fin d,c j • (u (i j)).2 := by
    rw [←Finset.sum_subset (Finset.subset_univ (Finset.univ.map i)) (fun j _ hj=>by rw [hz j hj,zero_smul])]
    rw [Finset.sum_map];simp_rw [hc]
  have HC : (∑ j : Fin e,(c' j)^2) = ∑ j : Fin d,(c j)^2 := by
    rw [←Finset.sum_subset (Finset.subset_univ (Finset.univ.map i)) (fun j _ hj=>by rw [hz j hj];norm_num)]
    rw [Finset.sum_map];simp_rw [hc]
  simpa only [HS,HC,Function.comp_apply] using hE c'

theorem endo_global_admissible_nonnegative {B : Submodule ℝ GradGraph} {E : ℝ} {d : ℕ} (hd : 0<d)
    (H : TraceFormAdmissible B E d) : 0≤E := by
  obtain ⟨u,hu,hO,hE⟩:=H
  let i : Fin d := ⟨0,hd⟩
  have H := hE (fun j=>if j=i then 1 else 0)
  have he : (∑ j : Fin d,(if j=i then (1:ℝ) else 0)^2)=1 := by simp
  rw [he,mul_one] at H
  exact (sq_nonneg _).trans H

open Classical in
def endoActualCount {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) (E : ℝ) : ℕ :=
  if hE : 0≤E then
    Nat.findGreatest (fun d=>TraceFormAdmissible (endoDirichletGraph (assembledDomain D q (printedBlockSignal q))) E d)
      (endoGlobalUpperCount hd hD q hE)
  else 0

theorem endo_actual_count_exact {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) (hq : (D-1)/(2-D)<(q:ℝ))
    (E : ℝ) (d : ℕ) :
    d≤endoActualCount hd hD q E ↔ TraceFormAdmissible (endoDirichletGraph (assembledDomain D q (printedBlockSignal q))) E d := by
  classical
  unfold endoActualCount
  split_ifs with hE
  · constructor
    · intro h
      apply endo_global_admissible_down h
      exact Nat.findGreatest_spec (Nat.zero_le _) (endo_global_admissible_zero _ _)
    · intro H
      apply Nat.le_findGreatest _ H
      apply endo_global_admissible_upper hd hD q hE d
      obtain ⟨u,hu,hO,hE⟩:=H
      exact ⟨u,fun i=>endo_completed_global_mixed hd hD q hq _ (hu i),hO,hE⟩
  · constructor
    · intro H
      rw [Nat.le_zero.mp H]
      exact endo_global_admissible_zero _ _
    · intro H
      by_contra! h
      exact hE (endo_global_admissible_nonnegative h H)

theorem endo_actual_count_upper {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) {E : ℝ} (hE : 0≤E) :
    (endoActualCount hd hD q E : ℝ)≤mixedRoomCounts D (2*q) (endoPaperMixedCount D q) E+passageCounts D q true E := by
  classical
  have H : endoActualCount hd hD q E≤endoGlobalUpperCount hd hD q hE := by
    simp only [endoActualCount,hE,dif_pos]
    exact Nat.findGreatest_le _
  exact (Nat.cast_le.mpr H).trans ((endo_global_upper_count_real hd hD q hE).le.trans
    (endo_actual_tile_count_sum hd hD q hE).2)

#print axioms endo_actual_count_exact
#print axioms endo_actual_count_upper
end EndoConnected
