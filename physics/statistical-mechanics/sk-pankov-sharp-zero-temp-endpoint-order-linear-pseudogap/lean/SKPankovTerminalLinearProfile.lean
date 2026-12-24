import SKPankovTerminalDensityIdentification
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Order.Compact

/-! Linear terminal pseudogap from the locally uniform inverse-flow
density limit outside zero and the actual two-sided preterminal wedge.
The terminal law is identified from the a.s. limiting field itself; the
small-field probability bounds are genuine integrals of that law. -/

open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace SKPankov
noncomputable section

/-- The local uniform limit, filled by zero at the origin, is an even
continuous nonnegative profile with the exact terminal linear order.
The wedge also upgrades convergence to uniform on each compact interval. -/
theorem terminal_linear_profile_and_compact_uniform_convergence
    (p : ℕ → ℝ → ℝ) (p₁ : ℝ → ℝ) (s : ℕ → ℝ)
    (hp : ∀ n, Continuous (p n)) (hpNN : ∀ n z, 0≤p n z)
    (hEven : ∀ n z, p n (-z)=p n z) (h₀ : p₁ 0=0)
    (hs : Tendsto s atTop (𝓝 0))
    (c C δ : ℝ) (hc : 0<c) (hC : 0<C) (hδ : 0<δ)
    (hW : ∀ᶠ n in atTop, ∀ z, |z|<δ →
      c*(s n+|z|) ≤ p n z ∧ p n z ≤ C*(s n+|z|))
    (hUnif : TendstoLocallyUniformlyOn p p₁ atTop ({0}ᶜ : Set ℝ)) :
    Continuous p₁ ∧ (∀ z, 0≤p₁ z) ∧ (∀ z, p₁ (-z)=p₁ z) ∧
      (∀ z, |z|<δ → c*|z|≤p₁ z ∧ p₁ z≤C*|z|) ∧
      (∀ a b : ℝ, TendstoUniformlyOn p p₁ atTop (Icc a b)) := by
  have hLim (z : ℝ) (hz : z≠0) : Tendsto (fun n => p n z) atTop (𝓝 (p₁ z)) :=
    hUnif.tendsto_at (by simpa)
  have hNN (z : ℝ) : 0≤p₁ z := by
    by_cases hz : z=0
    · simp [hz,h₀]
    · exact ge_of_tendsto (hLim z hz) (Filter.Eventually.of_forall fun n => hpNN n z)
  have hpEven (z : ℝ) : p₁ (-z)=p₁ z := by
    by_cases hz : z=0
    · simp [hz]
    · have h1 := hLim (-z) (neg_ne_zero.mpr hz)
      have he : (fun n => p n (-z)) = (fun n => p n z) := funext fun n => hEven n z
      rw [he] at h1
      exact tendsto_nhds_unique h1 (hLim z hz)
  have hW₁ (z : ℝ) (hzδ : |z|<δ) : c*|z|≤p₁ z ∧ p₁ z≤C*|z| := by
    by_cases hz : z=0
    · simp [hz,h₀]
    · have ht (A : ℝ) : Tendsto (fun n => A*(s n+|z|)) atTop (𝓝 (A*|z|)) := by
        simpa using tendsto_const_nhds.mul (hs.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => |z|) atTop (𝓝 |z|)))
      exact ⟨le_of_tendsto_of_tendsto (ht c) (hLim z hz)
          (hW.mono fun n hn => (hn z hzδ).1),
        le_of_tendsto_of_tendsto (hLim z hz) (ht C) (hW.mono fun n hn => (hn z hzδ).2)⟩
  have hcOn : ContinuousOn p₁ ({0}ᶜ : Set ℝ) :=
    hUnif.continuousOn (Filter.Eventually.of_forall fun n => (hp n).continuousOn)
  have hcont : Continuous p₁ := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z=0
    · subst z
      apply Metric.continuousAt_iff.mpr
      intro ε hε
      let r := min δ (ε/C)
      have hr : 0<r := lt_min hδ (div_pos hε hC)
      refine ⟨r,hr,?_⟩
      intro u hu
      have hu' : |u|<r := by simpa [Real.dist_eq] using hu
      have h1 := (hW₁ u (hu'.trans_le (min_le_left _ _))).2
      have h2 : C*|u|<ε := by
        simpa only [mul_comm] using (lt_div_iff₀ hC).mp (hu'.trans_le (min_le_right _ _))
      simpa [Real.dist_eq,h₀,abs_of_nonneg (hNN u)] using h1.trans_lt h2
    · have hmem : z∈({0}ᶜ : Set ℝ) := by simpa
      exact hcOn.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hmem)
  refine ⟨hcont,hNN,hpEven,hW₁,?_⟩
  intro a b
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let e := min (δ/2) (ε/(4*C))
  have he : 0<e := lt_min (by linarith only [hδ]) (div_pos hε (by positivity))
  have heδ : e<δ := (min_le_left _ _).trans_lt (by linarith only [hδ])
  have heε : 4*C*e≤ε := by
    have h := (le_div_iff₀ (show 0<4*C by positivity)).mp (min_le_right (δ/2) (ε/(4*C)))
    dsimp only [e]
    linarith only [show (4*C)*min (δ/2) (ε/(4*C)) ≤ ε by simpa only [mul_comm] using h]
  let K := Icc a b ∩ (fun z : ℝ => |z|) ⁻¹' Ici e
  have hKc : IsCompact K := isCompact_Icc.inter_right (isClosed_Ici.preimage continuous_abs)
  have hKsub : K⊆({0}ᶜ : Set ℝ) := by
    intro z hz
    simp only [mem_compl_iff,mem_singleton_iff]
    intro hz₀
    have hx : e≤|z| := hz.2
    rw [hz₀,abs_zero] at hx
    exact (not_le_of_gt he) hx
  have hU : TendstoUniformlyOn p p₁ atTop K :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isClosed_singleton.isOpen_compl).mp hUnif K hKsub hKc
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU ε hε,hW,hs.eventually (Iio_mem_nhds he)] with n hn hWn hsn
  intro z hz
  by_cases hzK : e≤|z|
  · exact hn z ⟨hz,hzK⟩
  · have hze : |z|<e := lt_of_not_ge hzK
    have hzδ : |z|<δ := hze.trans heδ
    have hu := (hW₁ z hzδ).2
    have hv := (hWn z hzδ).2
    have hsum : p₁ z + p n z < ε := by
      have h3 : C*(s n+2*|z|)<C*(3*e) :=
        mul_lt_mul_of_pos_left (by linarith only [hsn,hze]) hC
      have h4 : C*(3*e)<ε := by
        have heC : 0<C*e := mul_pos hC he
        linarith only [heε,heC]
      linarith only [hu,hv,h3,h4]
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith only [hsum,hNN z,hpNN n z],by linarith only [hsum,hNN z,hpNN n z]⟩

/-- Compact uniform convergence and continuity ensure a common finite
bound for the entire sequence on each compact interval. -/
theorem terminal_locally_bounded_sequence
    (p : ℕ → ℝ → ℝ) (p₁ : ℝ → ℝ)
    (hp : ∀ n, Continuous (p n)) (hp₁ : Continuous p₁)
    (hUnif : ∀ a b : ℝ, TendstoUniformlyOn p p₁ atTop (Icc a b)) :
    ∀ a b : ℝ, ∃ B : ℝ, 0≤B ∧ ∀ n z, z∈Icc a b → p n z≤B := by
  classical
  intro a b
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (f:=p₁) hp₁.continuousOn
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp (hUnif a b) 1 zero_lt_one)
  have hBn (n : ℕ) : ∃ B : ℝ, 0≤B ∧ ∀ z ∈ Icc a b, p n z ≤ B := by
    obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (f:=p n) (hp n).continuousOn
    exact ⟨max 0 B,le_max_left _ _,fun z hz => (hB ⟨z,hz,rfl⟩).trans (le_max_right _ _)⟩
  choose A hANN hA using hBn
  let B := max 0 M + 1 + ∑ n ∈ Finset.range N, A n
  have hsum : 0≤∑ n ∈ Finset.range N, A n := Finset.sum_nonneg fun n _ => hANN n
  refine ⟨B,by dsimp [B]; linarith only [le_max_left (0:ℝ) M,hsum],?_⟩
  intro n z hz
  by_cases hn : N≤n
  · have hd := hN n hn z hz
    rw [Real.dist_eq,abs_lt] at hd
    have hzM := hM ⟨z,hz,rfl⟩
    dsimp only [B]
    linarith only [hd.1,hzM,le_max_right (0:ℝ) M,hsum]
  · have hn' : n < N := lt_of_not_ge hn
    have hA' := hA n z hz
    have hSingle : A n≤∑ j ∈ Finset.range N, A j :=
      Finset.single_le_sum (fun j _ => hANN j) (Finset.mem_range.2 hn')
    dsimp only [B]
    linarith only [hA',hSingle,le_max_left (0:ℝ) M]

#print axioms terminal_linear_profile_and_compact_uniform_convergence
#print axioms terminal_locally_bounded_sequence

end
end SKPankov
