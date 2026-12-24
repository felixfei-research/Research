import SKPankovActualInverseTerminalComparison

/-! Actual uniform-on-earlier-strips convergence of inverse trajectories
as the terminal time tends to one. Monotonicity supplies a contraction,
and the common modulus is independent of the terminal spatial value. -/

open Set Filter MeasureTheory
open scoped Interval Topology

namespace SKPankov
noncomputable section

theorem actual_inverse_trajectory_terminal_uniform_limit
    (b : ℝ → ℝ → ℝ) (γ W : ℝ → ℝ) (Y : ℕ → ℝ → ℝ → ℝ)
    (s R : ℝ) (hsR : s≤R) (hR : R<1)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 (1:ℝ)))
    (htI : ∀ n, t n∈Icc s 1)
    (hγ : IntegrableOn γ (Icc s 1)) (hW : ContinuousOn W (Icc s 1))
    (hMono : ∀ r∈Icc s 1, Monotone (b r))
    (hY : ∀ n x, ContinuousOn (Y n x) (Icc s (t n)))
    (hBY : ∀ n x, ContinuousOn (fun r => b r (Y n x r)) (Icc s (t n)))
    (hmY : ∀ n x, Measurable (fun r => b r (Y n x r)))
    (hBound : ∀ n x r, r∈Icc s (t n) → |b r (Y n x r)|≤γ r)
    (hEq : ∀ n x r, r∈Icc s (t n) →
      Y n x r = x-(W (t n)-W r)-∫ v in r..t n, b v (Y n x v)) :
    ∃ Y₁ : ℝ → ℝ → ℝ,
      TendstoUniformlyOn (fun (n : ℕ) (q : ℝ × ℝ) => Y n q.1 q.2)
        (fun q : ℝ × ℝ => Y₁ q.1 q.2) atTop (univ ×ˢ Icc s R) := by
  have hs1 : s≤1 := hsR.trans hR.le
  have htW : Tendsto t atTop (𝓝[Icc s 1] (1:ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨ht,Filter.Eventually.of_forall htI⟩
  let G (v : ℝ) := ∫ z in s..v, γ z
  have hγU : IntegrableOn γ (uIcc s 1) := by simpa only [uIcc_of_le hs1] using hγ
  have hG : ContinuousOn G (Icc s 1) := by
    simpa only [G,uIcc_of_le hs1] using intervalIntegral.continuousOn_primitive_interval hγU
  have hWlim : Tendsto (fun n => W (t n)) atTop (𝓝 (W 1)) :=
    (hW 1 ⟨hs1,le_rfl⟩).tendsto.comp htW
  have hGlim : Tendsto (fun n => G (t n)) atTop (𝓝 (G 1)) :=
    (hG 1 ⟨hs1,le_rfl⟩).tendsto.comp htW
  have hRt : ∀ᶠ n in atTop, R≤t n := (ht.eventually (Ioi_mem_nhds hR)).mono fun _ h => h.le
  have hOrdered (n m : ℕ) (hnm : t n≤t m) (x r : ℝ) (hr : r∈Icc s R) (hnR : R≤t n) :
      |Y n x r-Y m x r|≤|W (t m)-W (t n)|+|G (t m)-G (t n)| := by
    have hsub : Icc s (t n)⊆Icc s 1 := Icc_subset_Icc_right (htI n).2
    have hγnm : IntervalIntegrable γ volume (t n) (t m) := by
      apply IntegrableOn.intervalIntegrable
      rw [uIcc_of_le hnm]
      exact hγ.mono_set (Icc_subset_Icc (htI n).1 (htI m).2)
    have hγsn : IntervalIntegrable γ volume s (t n) := by
      apply IntegrableOn.intervalIntegrable
      rw [uIcc_of_le (htI n).1]
      exact hγ.mono_set hsub
    have hInt : (∫ v in t n..t m, γ v) = G (t m)-G (t n) := by
      have hAdd := intervalIntegral.integral_add_adjacent_intervals hγsn hγnm
      change _ = _ at hAdd
      dsimp only [G]
      linarith only [hAdd]
    have h := actual_inverse_terminal_time_comparison b γ W (Y n x) (Y m x)
      s (t n) (t m) x x (htI n).1 hnm (hY n x) (hY m x) (hBY n x) (hBY m x)
      (hmY n x) (hmY m x) (fun v hv => hMono v (hsub hv)) hγnm
      (fun v hv => hBound m x v ⟨(htI n).1.trans hv.1,hv.2⟩)
      (hEq n x) (hEq m x) r ⟨hr.1,hr.2.trans hnR⟩
    simp only [sub_self,abs_zero,zero_add,hInt] at h
    exact h.trans (add_le_add_left (le_abs_self _) _)
  have hCauchy (ε : ℝ) (hε : 0<ε) :
      ∃ N : ℕ, ∀ n≥N, ∀ m≥N, ∀ x r : ℝ, r∈Icc s R →
        |Y n x r-Y m x r|<ε := by
    obtain ⟨N₁,hN₁⟩ := Metric.cauchySeq_iff.1 hWlim.cauchySeq (ε/2) (half_pos hε)
    obtain ⟨N₂,hN₂⟩ := Metric.cauchySeq_iff.1 hGlim.cauchySeq (ε/2) (half_pos hε)
    obtain ⟨N₃,hN₃⟩ := eventually_atTop.1 hRt
    let N := max (max N₁ N₂) N₃
    have h1 : N₁≤N := (le_max_left _ _).trans (le_max_left _ _)
    have h2 : N₂≤N := (le_max_right _ _).trans (le_max_left _ _)
    have h3 : N₃≤N := le_max_right _ _
    refine ⟨N,?_⟩
    intro n hn m hm x r hr
    by_cases hnm : t n≤t m
    · have h := hOrdered n m hnm x r hr (hN₃ _ (h3.trans hn))
      have hWb := hN₁ m (h1.trans hm) n (h1.trans hn)
      have hGb := hN₂ m (h2.trans hm) n (h2.trans hn)
      rw [Real.dist_eq] at hWb hGb
      linarith only [h,hWb,hGb]
    · have h := hOrdered m n (le_of_not_ge hnm) x r hr (hN₃ _ (h3.trans hm))
      have hWb := hN₁ n (h1.trans hn) m (h1.trans hm)
      have hGb := hN₂ n (h2.trans hn) m (h2.trans hm)
      rw [Real.dist_eq] at hWb hGb
      rw [abs_sub_comm (Y n x r) (Y m x r)]
      linarith only [h,hWb,hGb]
  have hExist (x r : ℝ) (hr : r∈Icc s R) : ∃ y, Tendsto (fun n => Y n x r) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨N,hN⟩ := hCauchy ε hε
    exact ⟨N,fun n hn m hm => by simpa only [Real.dist_eq] using hN n hn m hm x r hr⟩
  classical
  let Y₁ (x r : ℝ) := if hr : r∈Icc s R then Classical.choose (hExist x r hr) else 0
  have hLim (x r : ℝ) (hr : r∈Icc s R) : Tendsto (fun n => Y n x r) atTop (𝓝 (Y₁ x r)) := by
    simp only [Y₁,dif_pos hr]
    exact Classical.choose_spec (hExist x r hr)
  refine ⟨Y₁,?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := hCauchy (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  rintro ⟨x,r⟩ hq
  have hr : r∈Icc s R := hq.2
  have htDiff : Tendsto (fun m => |Y m x r-Y n x r|) atTop
       (𝓝 |Y₁ x r-Y n x r|) := (continuous_abs.tendsto _).comp ((hLim x r hr).sub tendsto_const_nhds)
  have hb : |Y₁ x r-Y n x r|≤ε/2 := le_of_tendsto htDiff
    ((eventually_ge_atTop N).mono fun m hm => (hN m hm n hn x r hr).le)
  rw [Real.dist_eq]
  exact hb.trans_lt (by linarith only [hε])

#print axioms actual_inverse_trajectory_terminal_uniform_limit

end
end SKPankov
