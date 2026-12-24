import SKPankovActualInverseDensityTerminalLimit

/-! Glue the limits on all compact spatial sets avoiding zero to one
actual density profile, and invoke the proved terminal law and small-field
mass endpoint. There is no assumed terminal density. -/

open Set Filter MeasureTheory
open scoped ENNReal Topology Interval

namespace SKPankov
noncomputable section

theorem actual_local_uniform_limit_from_away_sets
    (p_t : ℕ → ℝ → ℝ)
    (hL : ∀ (K : Set ℝ) (a M : ℝ), 0<a →
      (∀ x∈K,a≤|x| ∧ |x|≤M) →
      ∃ f : ℝ → ℝ,TendstoUniformlyOn p_t f atTop K) :
    ∃ p₁ : ℝ → ℝ,p₁ 0=0 ∧ TendstoLocallyUniformlyOn p_t p₁ atTop ({0}ᶜ : Set ℝ) := by
  classical
  have hPt (x : ℝ) (hx : x≠0) : ∃ y : ℝ,Tendsto (fun n=>p_t n x) atTop (𝓝 y) := by
    obtain ⟨f,hf⟩ := hL {x} |x| |x| (abs_pos.mpr hx) (by
      intro z hz
      rw [mem_singleton_iff.mp hz]
      exact ⟨le_rfl,le_rfl⟩)
    exact ⟨f x,hf.tendsto_at (mem_singleton x)⟩
  let p₁ (x : ℝ) := if hx : x≠0 then Classical.choose (hPt x hx) else 0
  have h₀ : p₁ 0=0 := by simp [p₁]
  have hP (x : ℝ) (hx : x≠0) : Tendsto (fun n=>p_t n x) atTop (𝓝 (p₁ x)) := by
    simp only [p₁,dif_pos hx]
    exact Classical.choose_spec (hPt x hx)
  refine ⟨p₁,h₀,?_⟩
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isClosed_singleton.isOpen_compl)]
  intro K hK hkc
  by_cases hKe : K.Nonempty
  · obtain ⟨z,hz,hzmin⟩ := hkc.exists_isMinOn hKe (f:=fun x=>|x|) continuous_abs.continuousOn
    have hz0 : z≠0 := by simpa using hK hz
    obtain ⟨M,hM⟩ := hkc.bddAbove_image (f:=fun x=>|x|) continuous_abs.continuousOn
    obtain ⟨f,hf⟩ := hL K |z| M (abs_pos.mpr hz0)
      (fun x hx => ⟨hzmin hx,hM ⟨x,hx,rfl⟩⟩)
    refine hf.congr_right ?_
    intro x hx
    have hx0 : x≠0 := by simpa using hK hx
    exact tendsto_nhds_unique (hf.tendsto_at hx) (hP x hx0)
  · exact Metric.tendstoUniformlyOn_iff.mpr (fun ε hε=>Filter.Eventually.of_forall fun _ x hx=>
      (hKe ⟨x,hx⟩).elim)

theorem actual_inverse_density_terminal_locally_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ → ℝ) (W : Ω → ℝ → ℝ) (m A : ℝ → ℝ → ℝ)
    (Y : Ω → ℕ → ℝ → ℝ → ℝ) (s : ℝ) (hs : s<1)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 (1:ℝ))) (htI : ∀ n, t n∈Ico s 1)
    (hγ : IntegrableOn γ (Icc s 1))
    (hγNN : ∀ r, 0≤γ r) (hm0 : ∀ r, m r 0=0)
    (hmBound : ∀ r y, |m r y|≤1) (hANN : ∀ r y, 0≤A r y)
    (hEven : ∀ r y, A r (-y)=A r y)
    (hConc : ∀ r, ConcaveOn ℝ (Ici 0) (m r))
    (hDeriv : ∀ r y, HasDerivAt (m r) (A r y) y)
    (hDerivCont : ∀ R, R<1 → ContinuousOn (fun q : ℝ×ℝ => γ q.1*A q.1 q.2)
      (Icc s R ×ˢ univ))
    (hPath : ∀ᵐ ω ∂P, ContinuousOn (W ω) (Icc s 1) ∧
      (∀ n x, ContinuousOn (Y ω n x) (Icc s (t n))) ∧
      (∀ n x, ContinuousOn (fun r => γ r*m r (Y ω n x r)) (Icc s (t n))) ∧
      (∀ n x, Measurable (fun r => γ r*m r (Y ω n x r))) ∧
      (∀ n x r, r∈Icc s (t n) →
        Y ω n x r=x-(W ω (t n)-W ω r)-∫ v in r..t n,γ v*m v (Y ω n x v)))
    (p : ℝ → ℝ) (hp : Continuous p) (hpNN : ∀ x, 0≤p x)
    (c : ℝ) (hc : 0≤c) (hRatio : ∀ x,p x≤p 0*Real.exp (c*|x|))
    (U : Ω → ℝ) (hU : ∀ᵐ ω ∂P, ∀ n, |W ω (t n)-W ω s|≤U ω)
    (hUI : Integrable (fun ω=>Real.exp (c*U ω)) P)
    (p_t : ℕ → ℝ → ℝ)
    (hMeas : ∀ n x, AEStronglyMeasurable (fun ω=>
      p (Y ω n x s)*Real.exp (-(∫ r in s..t n,γ r*A r (Y ω n x r)))) P)
    (hDensity : ∀ n x,p_t n x =
      ∫ ω,p (Y ω n x s)*Real.exp (-(∫ r in s..t n,γ r*A r (Y ω n x r))) ∂P) :
    ∃ p₁ : ℝ → ℝ,p₁ 0=0 ∧ TendstoLocallyUniformlyOn p_t p₁ atTop ({0}ᶜ : Set ℝ) := by
  apply actual_local_uniform_limit_from_away_sets
  intro K a M ha hK
  exact actual_inverse_density_terminal_uniform_on_away_sets P γ W m A Y s a M hs ha K hK
    t ht htI hγ hγNN hm0 hmBound hANN hEven hConc hDeriv hDerivCont hPath p hp hpNN c hc hRatio
    U hU hUI p_t (fun n x _=>hMeas n x) (fun n x _=>hDensity n x)

#print axioms actual_local_uniform_limit_from_away_sets
#print axioms actual_inverse_density_terminal_locally_uniform

end
end SKPankov
