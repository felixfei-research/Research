import GibbsFilterTarget
open scoped BigOperators
open Filter Set
namespace GibbsFit.Binary
theorem lifted_periodic_flip_bound {k : ℕ} (A : Block k → ℝ) (d n : ℕ)
    (i : Fin (n+(k+d)+1)) (u : Fin (n+(k+d)+1) → Bool) :
    cyclicEnergy (liftBlock (show k≤k+d by omega) A) (flip i u) -
      cyclicEnergy (liftBlock (show k≤k+d by omega) A) u ≤ 2*(blockInteraction A).normB := by
  let e := finCongr (circleLengthEq k d n)
  have he : (flip i u) ∘ e.symm = flip (e i) (u ∘ e.symm) := by
    funext j
    by_cases hj : j=e i
    · subst j
      simp only [Function.comp_def,e.symm_apply_apply,flip_at]
    · have ha : e.symm j ≠ i := fun hh => hj (by rw [← hh,e.apply_symm_apply])
      simp [Function.comp_def,flip_off hj,flip_off ha]
  rw [cyclicEnergy_liftBlock,cyclicEnergy_liftBlock]
  change cyclicEnergy A (flip i u ∘ e.symm) - cyclicEnergy A (u ∘ e.symm) ≤ _
  rw [he,← blockInteraction_circle,← blockInteraction_circle]
  exact (le_abs_self _).trans ((blockInteraction A).circle_flip (u ∘ e.symm) (e i))

noncomputable def profileSeq {k : ℕ} (A : Block k→ℝ) (n d : ℕ) : Block (k+d) → ℝ :=
  periodicGibbsFlow (liftBlock (show k≤k+d by omega) A) (n-d)

theorem exists_compact_thermal_profile {k : ℕ} (A : Block k → ℝ) :
    ∃ r : ∀ d, Block (k+d)→ℝ, ∃ F : Ultrafilter ℕ, (F : Filter ℕ) ≤ atTop ∧
      ∀ d, Tendsto (fun n => profileSeq A n d) (F : Filter ℕ) (nhds (r d)) := by
  classical
  let K : Set (∀ d, Block (k+d)→ℝ) := Set.pi Set.univ
    (fun _ => Set.pi Set.univ (fun _ => Icc (0:ℝ) 1))
  have hk : IsCompact K := isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  have hK (n : ℕ) : profileSeq A n ∈ K := by
    intro d _ b _
    have h := periodicGibbsFlow_normalized (liftBlock (show k≤k+d by omega) A) (n-d)
    refine ⟨h.1 b,?_⟩
    have hh := Finset.single_le_sum (f := profileSeq A n d) (fun e _ => h.1 e) (Finset.mem_univ b)
    exact hh.trans_eq h.2.1
  let F : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have hF : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hh : (F.map (profileSeq A) : Filter (∀ d, Block (k+d) → ℝ)) ≤ 𝓟 K := by
    apply le_principal_iff.mpr
    change {n : ℕ | profileSeq A n ∈ K} ∈ (F : Filter ℕ)
    exact Eventually.of_forall hK
  obtain ⟨r,hr,h⟩ := hk.ultrafilter_le_nhds (F.map (profileSeq A)) hh
  refine ⟨r,F,hF,fun d=>?_⟩
  exact (continuous_apply d).continuousAt.tendsto.comp h

theorem flow_of_thermal_filter {k : ℕ} (f r : Block k → ℝ)
    (F : Filter ℕ) [NeBot F] (ls : ℕ→ℕ)
    (ht : Tendsto (fun n => periodicGibbsFlow f (ls n)) F (nhds r)) :
    Flow (@src k) (@dst k) r := by
  refine ⟨?_,?_,?_⟩
  · intro b
    have hh := (continuous_apply b).continuousAt.tendsto.comp ht
    exact ge_of_tendsto hh (Eventually.of_forall fun n => (periodicGibbsFlow_normalized f (ls n)).1 b)
  · have h := (continuous_finset_sum Finset.univ (fun i (_:i ∈ Finset.univ) =>
      (continuous_apply i : Continuous (fun r : Block k → ℝ => r i)))).continuousAt.tendsto.comp ht
    have he : (fun n => ∑ e, periodicGibbsFlow f (ls n) e) = (fun _ : ℕ => (1:ℝ)) :=
      funext (fun n => (periodicGibbsFlow_normalized f (ls n)).2.1)
    change Tendsto (fun n => ∑ e, periodicGibbsFlow f (ls n) e) F (nhds (∑ e,r e)) at h
    rw [he] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · intro v
    have cont (z : Block k → Fin k → Bool) : Continuous (fun q : Block k → ℝ => outflow z q v) := by
      unfold outflow
      apply continuous_finset_sum
      intro e _
      by_cases he : z e=v <;> simp [he,continuous_apply,continuous_const]
    have h₁ := (cont (@src k)).continuousAt.tendsto.comp ht
    have h₂ := (cont (@dst k)).continuousAt.tendsto.comp ht
    change Tendsto (fun n => outflow (@src k) (periodicGibbsFlow f (ls n)) v) F (nhds (outflow (@src k) r v)) at h₁
    change Tendsto (fun n => outflow (@dst k) (periodicGibbsFlow f (ls n)) v) F (nhds (outflow (@dst k) r v)) at h₂
    have he : (fun n => outflow (@src k) (periodicGibbsFlow f (ls n)) v) =
        (fun n => outflow (@dst k) (periodicGibbsFlow f (ls n)) v) :=
      funext (fun n => (periodicGibbsFlow_normalized f (ls n)).2.2 v)
    rw [he] at h₁
    exact tendsto_nhds_unique h₁ h₂

theorem profiled_mean_lift {k : ℕ} (A g : Block k→ℝ) (d n : ℕ) (hn : d≤n) :
    mean (profileSeq A n d) (liftBlock (show k≤k+d by omega) g) =
      mean (periodicGibbsFlow A n) g := by
  unfold profileSeq
  rw [periodic_flow_energy_mean,periodic_flow_energy_mean]
  let c := finCongr (circleLengthEq k d (n-d))
  have he : n-d+d=n := Nat.sub_add_cancel hn
  let eq : (Fin ((n-d)+(k+d)+1)→Bool) ≃ (Fin ((n-d+d)+k+1)→Bool) :=
    Equiv.arrowCongr c (Equiv.refl _)
  have hh (u : Fin ((n-d)+(k+d)+1)→Bool) :
      cyclicEnergy (liftBlock (show k≤k+d by omega) A) u = cyclicEnergy A (eq u) :=
    cyclicEnergy_liftBlock d (n-d) A u
  have hh' (u : Fin ((n-d)+(k+d)+1)→Bool) :
      cyclicEnergy (liftBlock (show k≤k+d by omega) g) u = cyclicEnergy g (eq u) :=
    cyclicEnergy_liftBlock d (n-d) g u
  have h1 : cycExpectation (cyclicEnergy (liftBlock (show k≤k+d by omega) A) (n:=n-d))
      (cyclicEnergy (liftBlock (show k≤k+d by omega) g) (n:=n-d)) =
      cycExpectation (cyclicEnergy A (n:=n-d+d)) (cyclicEnergy g (n:=n-d+d)) := by
    unfold cycExpectation
    congr 1
    · apply Fintype.sum_equiv eq
      intro u
      rw [hh u,hh' u]
    · apply Fintype.sum_equiv eq
      intro u
      rw [hh u]
  rw [h1,circleLengthEq,he]
end GibbsFit.Binary
