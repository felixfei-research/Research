import FA1FRemoteConditionalTransfer
open Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

def blockToggle {l : ℕ} (v : FiniteState l) (i : Fin l) : FiniteState l :=
  Function.update v i (!(v i))

lemma blockToggle_setBit {l : ℕ} (i : Fin (l+1)) (s : Bool) (u : FiniteState l) :
    blockToggle (setBit i s u) i=setBit i (!s) u := by
  unfold blockToggle
  rw [setBit_apply_same,update_setBit]

lemma blockEnabled_setBit {l : ℕ} (i : Fin (l+1)) (s : Bool) (u : FiniteState l) :
    blockEnabled (setBit i s u) i ↔ blockEnabled (setBit i false u) i := by
  cases s
  · rfl
  constructor
  · rintro ⟨k,hk,hv⟩
    have H : k≠i := by
      rintro rfl
      rcases hk with hh|hh <;> omega
    exact ⟨k,hk,(setBit_apply_other i u H).trans hv⟩
  · rintro ⟨k,hk,hv⟩
    have H : k≠i := by
      rintro rfl
      rcases hk with hh|hh <;> omega
    exact ⟨k,hk,(setBit_apply_other i u H).symm.trans hv⟩

lemma blockMove_eq_or_toggle {l : ℕ} (u v : FiniteState l) (h : blockMove u v) :
    v=u ∨ ∃ i, blockEnabled u i ∧ v=blockToggle u i := by
  obtain ⟨i,hi,hv⟩ := h
  by_cases H : v i = u i
  · left
    funext k
    by_cases hk : k=i
    · simpa [hk] using H
    · exact (hv k hk).symm
  · right
    refine ⟨i,hi,?_⟩
    funext k
    by_cases hk : k=i
    · subst k
      have E : v i = !(u i) := by
        cases A : v i <;> cases B : u i <;> simp_all
      simpa [blockToggle] using E
    · simpa [blockToggle,Function.update_of_ne hk] using (hv k hk).symm

def edgeDiscrepancy {l : ℕ} (q : ℝ) (π : FiniteState l → ℝ) (u v : FiniteState l) : ℝ :=
  (π u*prefixReference q v - π v*prefixReference q u)^2

lemma remoteDirichlet_sum_oriented_le {l : ℕ} (q : ℝ) (π : FiniteState (l+1) → ℝ) :
    remoteDirichlet q π ≤ 2 * ∑ i : Fin (l+1), remote_oriented_energy i q π := by
  classical
  have H (u v : FiniteState (l+1)) :
      (if blockMove u v then edgeDiscrepancy q π u v else 0) ≤
        ∑ i : Fin (l+1), if blockEnabled u i ∧ v=blockToggle u i then
           edgeDiscrepancy q π u v else 0 := by
    have H0 (i : Fin (l+1)) : 0≤(if blockEnabled u i ∧ v=blockToggle u i then
           edgeDiscrepancy q π u v else 0) := by
      split
      · exact sq_nonneg _
      · exact le_rfl
    split
    · rename_i hm
      rcases blockMove_eq_or_toggle u v hm with rfl|⟨i,he,hv⟩
      · simp [edgeDiscrepancy]
      · have HH := Finset.single_le_sum
          (f:=fun k => if blockEnabled u k ∧ v=blockToggle u k then edgeDiscrepancy q π u v else 0)
          (fun k _=>H0 k) (Finset.mem_univ i)
        simpa [he,hv] using HH
    · exact Finset.sum_nonneg (fun i _=>H0 i)
  have HH (i : Fin (l+1)) :
      (∑ u : FiniteState (l+1), ∑ v : FiniteState (l+1),
          if blockEnabled u i ∧ v=blockToggle u i then edgeDiscrepancy q π u v else 0) =
        2 * remote_oriented_energy i q π := by
    have ES (u : FiniteState (l+1)) :
        (∑ v, if blockEnabled u i ∧ v=blockToggle u i then edgeDiscrepancy q π u v else 0) =
          if blockEnabled u i then edgeDiscrepancy q π u (blockToggle u i) else 0 := by
      by_cases h : blockEnabled u i
      · simp [h]
      · simp [h]
    simp_rw [ES]
    rw [sum_setBit i,Fintype.sum_bool]
    simp only [blockEnabled_setBit,blockToggle_setBit,Bool.not_true,Bool.not_false]
    unfold remote_oriented_energy
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases Hu : blockEnabled (setBit i false u) i <;> simp [Hu,edgeDiscrepancy] <;> ring
  unfold remoteDirichlet
  calc
    _ ≤ ∑ u : FiniteState (l+1), ∑ v : FiniteState (l+1), ∑ i : Fin (l+1),
        if blockEnabled u i ∧ v=blockToggle u i then edgeDiscrepancy q π u v else 0 :=
      Finset.sum_le_sum (fun u _=>Finset.sum_le_sum (fun v _=>H u v))
    _ = _ := by
      conv_lhs =>
        enter [2,u]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      simp_rw [HH,← Finset.mul_sum]

def actualExpectedRemoteEnergy (j l : ℕ) (q : ℝ) (ρ : Measure State) : ℝ :=
  ∑ a : FiniteState j, prefixLaw ρ a*remoteDirichlet q (remoteConditional (l:=l) ρ a)

theorem actualExpectedRemoteEnergy_le (j l : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    actualExpectedRemoteEnergy j (l+1) q ρ ≤ 2 * actualRemoteSiteEntropy j (l+1) q ρ := by
  classical
  unfold actualExpectedRemoteEnergy actualRemoteSiteEntropy
  calc
    _ ≤ ∑ a : FiniteState j, prefixLaw ρ a *
        (2 * ∑ i : Fin (l+1), remote_oriented_energy i q (remoteConditional ρ a)) := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (remoteDirichlet_sum_oriented_le q _)
        ENNReal.toReal_nonneg
    _ = 2 * ∑ i : Fin (l+1), ∑ a : FiniteState j,
        prefixLaw ρ a*remote_oriented_energy i q (remoteConditional ρ a) := by
      simp_rw [mul_left_comm _ (2:ℝ),← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [← Fin.sum_univ_eq_sum_range (fun k => siteDissipation (j+(l+1)) (j+k) q ρ)]
      apply Finset.sum_le_sum
      intro i _
      let I : Fin (j+(l+1)+1) := (Fin.natAdd j i).castSucc
      have H : I.val < j+(l+1) := by
        have hi := i.isLt
        change j+i.val < j+(l+1)
        omega
      change _ ≤ -(∫ x,localEntropy ((j+(l+1))+1) I.val q ρ x ∂ρ)
      rw [trueInteriorDissipation_exact I H hq hQ ρ hρ]
      exact remote_oriented_site_comparison i hq hQ ρ hρ

theorem actualExpectedRemoteEnergy_tendsto (l : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    Tendsto (fun j => actualExpectedRemoteEnergy j (l+1) q ρ) atTop (𝓝 0) := by
  have H : Tendsto (fun j=>2 * actualRemoteSiteEntropy j (l+1) q ρ) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (actualRemoteSiteEntropy_tendsto (l+1) hq hQ ρ hρ)
  refine squeeze_zero (fun j=> ?_) (fun j=>actualExpectedRemoteEnergy_le j l hq hQ ρ hρ) H
  exact Finset.sum_nonneg (fun a _=>mul_nonneg ENNReal.toReal_nonneg (remoteDirichlet_nonneg _ _))

#print axioms actualExpectedRemoteEnergy_tendsto
end FA1FFront
