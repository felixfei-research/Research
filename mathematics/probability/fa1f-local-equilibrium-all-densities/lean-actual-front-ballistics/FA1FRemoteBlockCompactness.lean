import FA1FRemoteBlockEnergy
open scoped BigOperators
noncomputable section
namespace FA1FFront

def remoteDistance {n : ℕ} (q : ℝ) (π : FiniteState n → ℝ) : ℝ :=
  ∑ u, |π u - remoteMixture q (π healthyBlock) u|

lemma continuous_remoteDistance {n : ℕ} (q : ℝ) :
    Continuous (remoteDistance (n:=n) q) := by
  classical
  unfold remoteDistance
  apply continuous_finset_sum
  intro u _
  apply Continuous.abs
  apply (continuous_apply u).sub
  unfold remoteMixture
  split
  · exact continuous_apply _
  · exact ((continuous_const.sub (continuous_apply _)).mul continuous_const).div_const _

lemma continuous_remoteDirichlet {n : ℕ} (q : ℝ) :
    Continuous (remoteDirichlet (n:=n) q) := by
  classical
  unfold remoteDirichlet
  apply continuous_finset_sum
  intro u _
  apply continuous_finset_sum
  intro v _
  split
  · exact (((continuous_apply u).mul continuous_const).sub
      ((continuous_apply v).mul continuous_const)).pow _
  · exact continuous_const

/-- For each actual finite healthy-boundary block, small internal dissipation
forces uniform proximity to its reversible mixture, with the healthy mass
left unchanged. No positive lower bound on the state probabilities is used. -/
theorem remote_small_energy_implies_mixture {n : ℕ} {q : ℝ} (hq : 0<q) (hQ : q<1)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ π : FiniteState n → ℝ,
      (∀ u,0≤π u) → (∑ u,π u=1) → remoteDirichlet q π < δ → remoteDistance q π < ε := by
  classical
  let K : Set (FiniteState n → ℝ) :=
    Set.Icc (fun _=>0) (fun _=>1) ∩ {π | (∑ u,π u)=1} ∩ {π | ε≤remoteDistance q π}
  have hK : IsCompact K :=
    (isCompact_Icc.inter_right (isClosed_eq (continuous_finset_sum _ (fun u _=>continuous_apply u))
      continuous_const)).inter_right (isClosed_le continuous_const (continuous_remoteDistance q))
  have hb (π : FiniteState n → ℝ) (hp : ∀ u,0≤π u) (hs : ∑ u,π u=1) :
      π∈Set.Icc (fun _=>0) (fun _=>1) := by
    refine ⟨hp,?_⟩
    intro u
    rw [← hs]
    exact Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ u)
  by_cases h : K.Nonempty
  · obtain ⟨π₀,hm,hmin⟩ := hK.exists_isMinOn h (continuous_remoteDirichlet q).continuousOn
    have hδ : 0<remoteDirichlet q π₀ := by
      refine lt_of_le_of_ne (remoteDirichlet_nonneg q π₀) ?_
      intro he
      have HM := remoteDirichlet_zero_actual_mixture hq hQ π₀ hm.1.2 he.symm
      have H : remoteDistance q π₀=0 := by
        unfold remoteDistance
        apply Finset.sum_eq_zero
        intro u _
        rw [show π₀ u = remoteMixture q (π₀ healthyBlock) u from congrFun HM u]
        simp only [sub_self,abs_zero]
      exact hε.not_ge (H ▸ hm.2)
    refine ⟨_,hδ,fun π hp hs hD=>?_⟩
    by_contra! hfar
    exact hD.not_ge (hmin (show π∈K from ⟨⟨hb π hp hs,hs⟩,hfar⟩))
  · exact ⟨1,by norm_num,fun π hp hs _ => lt_of_not_ge (fun hf =>
      h ⟨π,⟨⟨hb π hp hs,hs⟩,hf⟩⟩)⟩

#print axioms remote_small_energy_implies_mixture
end FA1FFront
