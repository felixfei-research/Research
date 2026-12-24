import SKPankovActualInverseWeightUniform

/-! The original stochastic inverse-density integrand has a uniform
pathwise terminal limit on bounded spatial sets separated from zero.
The weights are expressed using the actual inverse paths and exact
integrated drift derivative, not a supplied converging density. -/

open Set Filter MeasureTheory
open scoped Interval Topology

namespace SKPankov
noncomputable section

theorem actual_inverse_pathwise_terminal_weight
    (γ W : ℝ → ℝ) (m A : ℝ → ℝ → ℝ) (Y : ℕ → ℝ → ℝ → ℝ)
    (s a M : ℝ) (hs : s<1) (ha : 0<a) (K : Set ℝ)
    (hK : ∀ x∈K, a≤|x| ∧ |x|≤M)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 (1:ℝ)))
    (htI : ∀ n, t n∈Ico s 1)
    (hγ : IntegrableOn γ (Icc s 1)) (hW : ContinuousOn W (Icc s 1))
    (hγNN : ∀ r, 0≤γ r) (hm0 : ∀ r, m r 0=0)
    (hmBound : ∀ r y, |m r y|≤1) (hANN : ∀ r y, 0≤A r y)
    (hEven : ∀ r y, A r (-y)=A r y)
    (hConc : ∀ r, ConcaveOn ℝ (Ici 0) (m r))
    (hDeriv : ∀ r y, HasDerivAt (m r) (A r y) y)
    (hDerivCont : ∀ R, R<1 → ContinuousOn (fun q : ℝ×ℝ => γ q.1*A q.1 q.2)
      (Icc s R ×ˢ univ))
    (hY : ∀ n x, ContinuousOn (Y n x) (Icc s (t n)))
    (hBY : ∀ n x, ContinuousOn (fun r => γ r*m r (Y n x r)) (Icc s (t n)))
    (hmY : ∀ n x, Measurable (fun r => γ r*m r (Y n x r)))
    (hEq : ∀ n x r, r∈Icc s (t n) →
      Y n x r=x-(W (t n)-W r)-∫ v in r..t n,γ v*m v (Y n x v))
    (p : ℝ → ℝ) (hp : Continuous p) :
    ∃ f : ℝ → ℝ, TendstoUniformlyOn
      (fun n x => p (Y n x s)*Real.exp (-(∫ r in s..t n,γ r*A r (Y n x r))))
      f atTop K := by
  let b (r y : ℝ) := γ r*m r y
  let D (q : ℝ×ℝ) := γ q.1*A q.1 q.2
  let J (n : ℕ) (x : ℝ) := ∫ r in s..t n,D (r,Y n x r)
  have htI' (n : ℕ) : t n∈Icc s 1 := ⟨(htI n).1,(htI n).2.le⟩
  have hBound (n : ℕ) (x r : ℝ) (_ : r∈Icc s (t n)) : |b r (Y n x r)|≤γ r := by
    rw [show b r (Y n x r)=γ r*m r (Y n x r) by rfl,abs_mul,abs_of_nonneg (hγNN r)]
    exact mul_le_of_le_one_right (hγNN r) (hmBound _ _)
  have hMono (r : ℝ) (_ : r∈Icc s 1) : Monotone (b r) := by
    have hmon : Monotone (m r) := monotone_of_hasDerivAt_nonneg (hDeriv r) (hANN r)
    exact fun _ _ h => mul_le_mul_of_nonneg_left (hmon h) (hγNN r)
  obtain ⟨Y₁,hY₁⟩ := actual_inverse_trajectory_terminal_uniform_limit b γ W Y s s le_rfl hs
    t ht htI' hγ hW hMono hY hBY hmY hBound hEq
  have hu : TendstoUniformlyOn (fun n x=>Y n x s) (fun x=>Y₁ x s) atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hY₁ ε hε] with n hn x hx
    exact hn (x,s) ⟨mem_univ _,⟨le_rfl,le_rfl⟩⟩
  obtain ⟨J₁,hJ₁⟩ := actual_inverse_jacobian_uniform_on_spatial_set γ W m A Y s a M hs ha K
    hK t ht htI hγ hW hγNN hm0 hmBound hANN hEven hConc hDeriv hDerivCont hY hBY hmY hEq
  have hj : TendstoUniformlyOn J J₁ atTop K := hJ₁
  have hYn (n : ℕ) : ∃ B : ℝ, ∀ x∈K, ∀ r∈Icc s (t n), |Y n x r|≤B := by
    obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (f:=fun r=>|Y n 0 r|) ((hY n 0).abs)
    refine ⟨max 0 M+max 0 B,?_⟩
    intro x hx r hr
    have hc := actual_inverse_flow_contracts b W (Y n x) (Y n 0) s (t n) x 0 (htI n).1
      (hY n x) (hY n 0) (hBY n x) (hBY n 0) (hmY n x) (hmY n 0)
      (fun r hr=>hMono r ⟨hr.1,hr.2.trans (htI' n).2⟩)
      (hEq n x) (hEq n 0) r hr
    rw [sub_zero] at hc
    have hb := hB ⟨r,hr,rfl⟩
    have h := abs_add_le (Y n x r-Y n 0 r) (Y n 0 r)
    rw [sub_add_cancel] at h
    linarith [le_max_right (0:ℝ) M,le_max_right (0:ℝ) B,(hK x hx).2]
  have huB (n : ℕ) : ∃ B : ℝ, ∀ x∈K, |Y n x s|≤B := by
    obtain ⟨B,hB⟩ := hYn n
    exact ⟨B, fun x hx=>hB x hx s ⟨le_rfl,(htI n).1⟩⟩
  have hjB (n : ℕ) : ∃ B : ℝ, ∀ x∈K, |J n x|≤B := by
    obtain ⟨B,hB⟩ := hYn n
    let L := Icc s (t n) ×ˢ Icc (-B) B
    have hDC : ContinuousOn D L := (hDerivCont (t n) (htI n).2).mono fun q h=>⟨h.1,mem_univ _⟩
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image (f:=fun q=>|D q|) hDC.abs
    refine ⟨max 0 C*(t n-s),?_⟩
    intro x hx
    have hFC : ContinuousOn (fun r=>D (r,Y n x r)) (Icc s (t n)) :=
      (hDerivCont (t n) (htI n).2).comp (continuous_id.continuousOn.prodMk (hY n x))
        (fun r hr=>⟨hr,mem_univ _⟩)
    have hI : IntervalIntegrable (fun r=>D (r,Y n x r)) volume s (t n) := hFC.intervalIntegrable_of_Icc (htI n).1
    have hM : ∀ r∈Icc s (t n), |D (r,Y n x r)|≤max 0 C := by
      intro r hr
      exact (hC ⟨(r,Y n x r),⟨hr,abs_le.mp (hB x hx r hr)⟩,rfl⟩).trans (le_max_right _ _)
    dsimp only [J]
    calc
      _ ≤ ∫ r in s..t n,|D (r,Y n x r)| := intervalIntegral.abs_integral_le_integral_abs (htI n).1
      _ ≤ ∫ _ in s..t n,max 0 C := intervalIntegral.integral_mono_on (htI n).1 hI.abs intervalIntegrable_const hM
      _ = _ := by rw [intervalIntegral.integral_const]; simp [smul_eq_mul,mul_comm]
  exact ⟨_,actual_uniform_inverse_weight K p hp _ J _ J₁ hu hj huB hjB⟩

#print axioms actual_inverse_pathwise_terminal_weight

end
end SKPankov
