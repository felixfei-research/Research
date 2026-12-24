import SKPankovActualPathwiseTerminalWeight

/-! On compact spatial sets away from zero, the original inverse-density
formula converges uniformly at the terminal time. The proof derives the
integrable envelope from the original fixed-time density ratio and the
actual inverse displacement. The probability model supplies measurable
weights and the exponential moment of the driver's supremum. -/

open Set Filter MeasureTheory
open scoped Interval Topology

namespace SKPankov
noncomputable section

theorem actual_inverse_density_terminal_uniform_on_away_sets
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ → ℝ) (W : Ω → ℝ → ℝ) (m A : ℝ → ℝ → ℝ)
    (Y : Ω → ℕ → ℝ → ℝ → ℝ)
    (s a M : ℝ) (hs : s<1) (ha : 0<a) (K : Set ℝ)
    (hK : ∀ x∈K, a≤|x| ∧ |x|≤M)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 (1:ℝ)))
    (htI : ∀ n, t n∈Ico s 1)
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
    (hMeas : ∀ n x, x∈K → AEStronglyMeasurable (fun ω=>
      p (Y ω n x s)*Real.exp (-(∫ r in s..t n,γ r*A r (Y ω n x r)))) P)
    (hDensity : ∀ n x, x∈K → p_t n x =
      ∫ ω,p (Y ω n x s)*Real.exp (-(∫ r in s..t n,γ r*A r (Y ω n x r))) ∂P) :
    ∃ p₁ : ℝ → ℝ,TendstoUniformlyOn p_t p₁ atTop K := by
  let Γ := ∫ r in s..1,γ r
  let F (n : ℕ) (ω : Ω) (x : ℝ) :=
    p (Y ω n x s)*Real.exp (-(∫ r in s..t n,γ r*A r (Y ω n x r)))
  let B (ω : Ω) := (p 0*Real.exp (c*(max 0 M+Γ)))*Real.exp (c*U ω)
  have hBI : Integrable B P := hUI.const_mul _
  have hDom : ∀ᵐ ω ∂P, ∀ n x, x∈K → |F n ω x|≤B ω := by
    filter_upwards [hPath,hU] with ω hω hUω
    rcases hω with ⟨hW,hY,hBY,hmY,hEq⟩
    intro n x hx
    have hst := (htI n).1
    have ht1 := (htI n).2.le
    have hγst : IntervalIntegrable γ volume s (t n) := by
      apply IntegrableOn.intervalIntegrable
      rw [uIcc_of_le hst]
      exact hγ.mono_set (Icc_subset_Icc_right ht1)
    have hγt1 : IntervalIntegrable γ volume (t n) 1 := by
      apply IntegrableOn.intervalIntegrable
      rw [uIcc_of_le ht1]
      exact hγ.mono_set (Icc_subset_Icc_left hst)
    have hγle : (∫ r in s..t n,γ r)≤Γ := by
      have h := intervalIntegral.integral_add_adjacent_intervals hγst hγt1
      have hN : 0≤(∫ r in t n..1,γ r) := intervalIntegral.integral_nonneg_of_forall ht1 hγNN
      dsimp [Γ]
      linarith only [h,hN]
    let b (r y : ℝ) := γ r*m r y
    have hBound (v : ℝ) (_ : v∈Icc s (t n)) : |b v (Y ω n x v)|≤γ v := by
      rw [show b v (Y ω n x v)=γ v*m v (Y ω n x v) by rfl,abs_mul,abs_of_nonneg (hγNN v)]
      exact mul_le_of_le_one_right (hγNN v) (hmBound _ _)
    have hDisp := actual_inverse_path_displacement b γ (W ω) (Y ω n x) s (t n) x hst
      ((hBY n x).intervalIntegrable_of_Icc hst) hγst hBound (hEq n x s ⟨le_rfl,hst⟩)
    have hYb := abs_add_le (Y ω n x s-x) x
    rw [sub_add_cancel] at hYb
    have hAbs : |Y ω n x s|≤max 0 M+Γ+U ω := by
      linarith only [hDisp,hYb,hγle,hUω n,(hK x hx).2,le_max_right (0:ℝ) M]
    have hExp : Real.exp (c*|Y ω n x s|)≤Real.exp (c*(max 0 M+Γ+U ω)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hAbs hc)
    have hpB : p (Y ω n x s)≤B ω := by
      dsimp only [B]
      calc
        _ ≤ p 0*Real.exp (c*|Y ω n x s|) := hRatio _
        _ ≤ p 0*Real.exp (c*(max 0 M+Γ+U ω)) := mul_le_mul_of_nonneg_left hExp (hpNN 0)
        _ = _ := by rw [mul_add,Real.exp_add,mul_assoc]
    have hJ : 0≤(∫ r in s..t n,γ r*A r (Y ω n x r)) :=
      intervalIntegral.integral_nonneg_of_forall hst (fun r=>mul_nonneg (hγNN r) (hANN _ _))
    have hE : Real.exp (-(∫ r in s..t n,γ r*A r (Y ω n x r)))≤1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hJ)
    dsimp only [F]
    rw [abs_of_nonneg (mul_nonneg (hpNN _) (Real.exp_pos _).le)]
    exact (mul_le_of_le_one_right (hpNN _) hE).trans hpB
  have hPathL : ∀ᵐ ω ∂P, ∃ f : ℝ → ℝ,TendstoUniformlyOn (fun n => F n ω) f atTop K := by
    filter_upwards [hPath] with ω hω
    rcases hω with ⟨hW,hY,hBY,hmY,hEq⟩
    exact actual_inverse_pathwise_terminal_weight γ (W ω) m A (Y ω) s a M hs ha K hK
      t ht htI hγ hW hγNN hm0 hmBound hANN hEven hConc hDeriv hDerivCont hY hBY hmY hEq p hp
  obtain ⟨p₁,hL⟩ := actual_inverse_density_expectation_limit_exists P K F B hMeas hBI hDom hPathL
  refine ⟨p₁,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hL ε hε] with n hn x hx
  rw [hDensity n x hx]
  exact hn x hx

#print axioms actual_inverse_density_terminal_uniform_on_away_sets

end
end SKPankov
