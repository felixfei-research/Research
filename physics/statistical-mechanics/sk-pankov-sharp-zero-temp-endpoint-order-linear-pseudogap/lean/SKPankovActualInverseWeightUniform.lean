import SKPankovActualInverseDensityExpectation

/-! Actual inverse weights use the initial density evaluated along the
inverse trajectory and the exponential of the integrated drift derivative.
Compact continuity, rather than uniform continuity of the initial density
on the whole real line, suffices. -/

open Set Filter MeasureTheory
open scoped Topology

namespace SKPankov
noncomputable section

theorem actual_uniform_inverse_weight
    (K : Set ℝ) (p : ℝ → ℝ) (hp : Continuous p)
    (u j : ℕ → ℝ → ℝ) (u₁ j₁ : ℝ → ℝ)
    (hu : TendstoUniformlyOn u u₁ atTop K)
    (hj : TendstoUniformlyOn j j₁ atTop K)
    (huB : ∀ n, ∃ M : ℝ, ∀ x∈K, |u n x|≤M)
    (hjB : ∀ n, ∃ M : ℝ, ∀ x∈K, |j n x|≤M) :
    TendstoUniformlyOn (fun n x => p (u n x)*Real.exp (-j n x))
      (fun x => p (u₁ x)*Real.exp (-j₁ x)) atTop K := by
  obtain ⟨Nu,hNu⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one)
  obtain ⟨Nj,hNj⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp hj 1 zero_lt_one)
  let N := max Nu Nj
  obtain ⟨Bu,hBu⟩ := huB N
  obtain ⟨Bj,hBj⟩ := hjB N
  let B := max (max 0 Bu) (max 0 Bj)+2
  have hb : 0<B := by dsimp [B]; linarith [le_max_left (0:ℝ) Bu,le_max_left (max 0 Bu) (max 0 Bj)]
  have hLu (x : ℝ) (hx : x∈K) : |u₁ x|≤Bu+1 := by
    have hd := hNu N (le_max_left _ _) x hx
    rw [Real.dist_eq] at hd
    have h := abs_add_le (u₁ x-u N x) (u N x)
    rw [sub_add_cancel] at h
    linarith [hBu x hx]
  have hLj (x : ℝ) (hx : x∈K) : |j₁ x|≤Bj+1 := by
    have hd := hNj N (le_max_right _ _) x hx
    rw [Real.dist_eq] at hd
    have h := abs_add_le (j₁ x-j N x) (j N x)
    rw [sub_add_cancel] at h
    linarith [hBj x hx]
  let L := Icc (-B) B ×ˢ Icc (-B) B
  let G (q : ℝ×ℝ) := p q.1*Real.exp (-q.2)
  have hc : Continuous G := (hp.comp continuous_fst).mul (Real.continuous_exp.comp continuous_snd.neg)
  have hUC : UniformContinuousOn G L := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc.continuousOn
  have hL₁ (x : ℝ) (hx : x∈K) : (u₁ x,j₁ x)∈L := by
    refine ⟨abs_le.mp ((hLu x hx).trans ?_),abs_le.mp ((hLj x hx).trans ?_)⟩
    · dsimp [B]; linarith [le_max_right (0:ℝ) Bu,le_max_left (max 0 Bu) (max 0 Bj)]
    · dsimp [B]; linarith [le_max_right (0:ℝ) Bj,le_max_right (max 0 Bu) (max 0 Bj)]
  have hL (n : ℕ) (hn : N≤n) (x : ℝ) (hx : x∈K) : (u n x,j n x)∈L := by
    have huδ := hNu n ((le_max_left _ _).trans hn) x hx
    have hjδ := hNj n ((le_max_right _ _).trans hn) x hx
    rw [Real.dist_eq,abs_sub_comm] at huδ hjδ
    have h1 := abs_add_le (u n x-u₁ x) (u₁ x)
    have h2 := abs_add_le (j n x-j₁ x) (j₁ x)
    rw [sub_add_cancel] at h1 h2
    refine ⟨abs_le.mp ?_,abs_le.mp ?_⟩
    · dsimp [B]; linarith [hLu x hx,le_max_right (0:ℝ) Bu,le_max_left (max 0 Bu) (max 0 Bj)]
    · dsimp [B]; linarith [hLj x hx,le_max_right (0:ℝ) Bj,le_max_right (max 0 Bu) (max 0 Bj)]
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hGδ⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ,
    Metric.tendstoUniformlyOn_iff.mp hj δ hδ,eventually_ge_atTop N] with n hun hjn hn x hx
  have hd : dist (u₁ x,j₁ x) (u n x,j n x)<δ := by
    rw [Prod.dist_eq]
    exact max_lt (hun x hx) (hjn x hx)
  exact hGδ _ (hL₁ x hx) _ (hL n hn x hx) hd

#print axioms actual_uniform_inverse_weight

end
end SKPankov
