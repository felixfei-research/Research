import MuellerPairCoordinates
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace MuellerPair

variable {d : ℕ}
abbrev PairE := Euc (d+d)
noncomputable def actualPairSingular (p κ : ℝ) (x : PairE (d:=d)) : ℝ≥0∞ :=
  if (pairCoordinate d x).2=0 then ⊤ else ENNReal.ofReal (pairPotential p κ (pairCoordinate d x).2)
noncomputable def actualPairTruncated (p κ N : ℝ) (x : PairE (d:=d)) : ℝ :=
  truncatedPairPotential p κ N (pairCoordinate d x).2

theorem actualPairSingular_measurable (p κ : ℝ) :
    Measurable (actualPairSingular (d:=d) p κ) := by
  have hy : Measurable (fun x : PairE (d:=d) => (pairCoordinate d x).2) :=
    measurable_snd.comp (pairCoordinate d).measurable
  unfold actualPairSingular pairPotential
  apply Measurable.ite (hy (measurableSet_singleton _)) measurable_const
  apply ENNReal.measurable_ofReal.comp
  exact measurable_const.mul (hy.norm.pow_const _)

theorem actualPairTruncated_le (p κ N : ℝ) (hN : 0≤N) :
    (∀ x,0≤actualPairTruncated (d:=d) p κ N x) ∧
    ∀ x,ENNReal.ofReal (actualPairTruncated (d:=d) p κ N x)≤
      actualPairSingular p κ x := by
  constructor
  · intro x
    unfold actualPairTruncated truncatedPairPotential pairPotential
    split
    · exact hN
    · exact le_min hN (by positivity)
  · intro x
    unfold actualPairTruncated truncatedPairPotential actualPairSingular
    split
    · simp_all
    · exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

noncomputable def heatEnd (κ : PairE (d:=d)→PairE (d:=d)→ℝ≥0∞)
    (m : Measure (PairE (d:=d))) (f : PairE (d:=d)→ℝ) (x : PairE (d:=d)) : ℝ≥0∞ :=
  ∫⁻ y,κ x y*ENNReal.ofReal (f y) ∂m

/-- Standard bounded-potential heat and spectral facts, for the actual scaled annular
test and actual Dirichlet domain. No field-to-measure comparison or blowup is assumed. -/
structure PairHeatSpectralFacts (p κ a T t : ℝ)
    (Ω : Set (PairE (d:=d))) (ν₀ : Measure (PairE (d:=d)))
    (g h : Euc d→ℝ) (f χ : PairE (d:=d)→ℝ) where
  heat (ε : ℝ) : ClassicalDirichletHeat Ω (actualPairTruncated p κ (physicalAnnularTruncation p κ a ε)) T
  truncatedLip : ∀ ε>0, ∃ L≥0,∀ x z : PairE (d:=d),
    |actualPairTruncated p κ (physicalAnnularTruncation p κ a ε) x -
      actualPairTruncated p κ (physicalAnnularTruncation p κ a ε) z|≤L*‖x-z‖
  freeKernel : PairE (d:=d)→PairE (d:=d)→ℝ≥0∞
  thirdKernel : ℝ→PairE (d:=d)→PairE (d:=d)→ℝ≥0∞
  measurableKernel : ∀ ε x, Measurable (thirdKernel ε x)
  nonnegativePotentialDomination : ∀ ε>0,∀ x y,freeKernel x y≤thirdKernel ε x y
  semigroupThirds : ∀ ε>0,
    ENNReal.ofReal (∫ x,χ x*(heat ε).evolve t f x ∂ν₀) =
      ∫⁻ x,∫⁻ y,heatEnd (thirdKernel ε) volume f x * thirdKernel ε x y *
        heatEnd (thirdKernel ε) ν₀ χ y
  spectral : ℝ→Measure ℝ
  spectralProbability : ∀ ε>0,IsProbabilityMeasure (spectral ε)
  spectralFirstIntegrable : ∀ ε>0, Integrable (fun lam : ℝ => lam) (spectral ε)
  spectralExpIntegrable : ∀ ε>0, Integrable (fun lam : ℝ => Real.exp ((t/3)*lam)) (spectral ε)
  spectralForm : ∀ ε>0,
    (∫ lam,lam ∂spectral ε) = annularPotentialForm p κ (physicalAnnularTruncation p κ a ε)
      (annularPair ε g h) - kineticForm (annularPair ε g h)
  spectralHeat : ∀ ε>0,
    ENNReal.ofReal (∫ lam,Real.exp ((t/3)*lam) ∂spectral ε) =
      ∫⁻ x,∫⁻ y,ENNReal.ofReal (coordinateTrial ε g h x) * thirdKernel ε x y *
        ENNReal.ofReal (coordinateTrial ε g h y)

theorem heat_end_minorant {f : PairE (d:=d)→ℝ} {m : Measure (PairE (d:=d))}
    {K₀ K : PairE (d:=d)→PairE (d:=d)→ℝ≥0∞} {b : ℝ} (x : PairE (d:=d))
    (hb : 0≤b) (hK : ∀ x y,K₀ x y≤K x y) (h0 : ∀ y∈Function.support f,ENNReal.ofReal b≤K₀ x y) :
    ENNReal.ofReal b*(∫⁻ y,ENNReal.ofReal (f y) ∂m)≤heatEnd K m f x := by
  unfold heatEnd
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  dsimp only
  by_cases hy : y∈Function.support f
  · exact mul_le_mul_right' ((h0 y hy).trans (hK x y)) _
  · simp [Function.notMem_support.mp hy]

theorem actual_pair_nonexistence {p κ a T t : ℝ}
    (ν : WeakPositivePair T (actualPairSingular (d:=d) p κ)) (K : CompactMollifierFamily (d:=d+d))
    {Ω : Set (PairE (d:=d))} {f χ : PairE (d:=d)→ℝ} {g h : Euc d→ℝ}
    (heat : PairHeatSpectralFacts p κ a T t Ω (ν.law 0) g h f χ)
    (ht : 0<t) (htT : t≤T) (hp0 : 0≤p) (ha : 0<a)
    (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x,0≤f x)
    (hfo : Function.support f⊆Ω)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχ0 : ∀ x,0≤χ x) (hχ1 : ∀ x,χ x≤1)
    (hFpos : 0<∫ x,f x) (hXpos : 0<∫ x,χ x ∂ν.law 0)
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (hgn : (∫ z,g z^2)=1) (hhn : (∫ r,h r^2)=1)
    (hg0 : Integrable (fun z => g z^2) volume)
    (hg1 : Integrable (fun z => ‖fderiv ℝ g z‖^2) volume)
    (hh0 : ∀ ε>0, Integrable (fun r => normalizedDilation ε h r^2) volume)
    (hh1 : ∀ ε>0, Integrable (fun r => ‖fderiv ℝ (normalizedDilation ε h) r‖^2) volume)
    (hSupport : ∀ r, h r≠0 → a≤‖r‖)
    (hV : 0 < κ^2/(2:ℝ)^(p/2)*(∫ r,‖r‖^(-p)*h r^2))
    (hp : 2<p ∨ (p=2 ∧ normalizedRelativeKinetic h/2 <
      κ^2/(2:ℝ)^(p/2)*(∫ r,‖r‖^(-p)*h r^2)))
    {G B b₁ b₀ : ℝ} (hG : 0<G) (hB : 0<B) (hb₁ : 0<b₁) (hb₀ : 0<b₀)
    (hgN : ∀ z,0≤g z) (hhN : ∀ r,0≤h r)
    (hgBd : ∀ z,g z≤G) (hhBd : ∀ r,h r≤B)
    (S : Set (PairE (d:=d)))
    (hS : ∀ᶠ ε : ℝ in 𝓝[>] 0, Function.support (coordinateTrial ε g h)⊆S)
    (hFree1 : ∀ x∈S,∀ y∈Function.support f, ENNReal.ofReal b₁≤heat.freeKernel x y)
    (hFree0 : ∀ x∈S,∀ y∈Function.support χ, ENNReal.ofReal b₀≤heat.freeKernel x y) : False := by
  letI := ν.locallyFinite t
  letI := ν.locallyFinite 0
  let m₁ := b₁*(∫ x,f x)
  let m₀ := b₀*(∫ x,χ x ∂ν.law 0)
  let M := G*B
  have hm₁ : 0<m₁ := mul_pos hb₁ hFpos
  have hm₀ : 0<m₀ := mul_pos hb₀ hXpos
  have hM : 0<M := mul_pos hG hB
  have hFint : Integrable f volume := hf.integrable_of_hasCompactSupport hfc
  have hXint : Integrable χ (ν.law 0) := hχ.integrable_of_hasCompactSupport hχc
  let Q := ENNReal.ofReal (∫ x,f x ∂ν.law t)
  obtain ⟨c,hc,hRay⟩ := actual_annular_rayleigh_escape g h ha hp0 hg hh hgn hhn hg0 hg1 hh0 hh1 hSupport hV hp
  refine impossible_finite_hot_pair_bound (m:=m₁*m₀/M^2) (c:=c) (t:=t)
    (by positivity) hc ht (d:ℝ) Q ENNReal.ofReal_ne_top ?_
  filter_upwards [hRay,hS,show ∀ᶠ ε : ℝ in 𝓝[>] 0,0<ε from self_mem_nhdsWithin] with ε hR hSε hε
  haveI := heat.spectralProbability ε hε
  let N := physicalAnnularTruncation p κ a ε
  have hN : 0≤N := by unfold N physicalAnnularTruncation; positivity
  have hWt := actualPairTruncated_le (d:=d) p κ N hN
  obtain ⟨L,hL,hLip⟩ := heat.truncatedLip ε hε
  have hComp := actual_dirichlet_pair_compact_cutoff ν (actualPairSingular_measurable p κ) K
    (heat.heat ε) hWt.1 hWt.2 hL hLip ht htT hf hfc hf0 hfo hχ hχc hχ0 hχ1
  have hA (x) (hx : x∈S) : ENNReal.ofReal m₁ ≤ heatEnd (heat.thirdKernel ε) volume f x := by
    rw [ENNReal.ofReal_mul hb₁.le, ofReal_integral_eq_lintegral_ofReal hFint (Eventually.of_forall hf0)]
    exact heat_end_minorant x hb₁.le (heat.nonnegativePotentialDomination ε hε) (hFree1 x hx)
  have hB' (x) (hx : x∈S) : ENNReal.ofReal m₀ ≤ heatEnd (heat.thirdKernel ε) (ν.law 0) χ x := by
    rw [ENNReal.ofReal_mul hb₀.le, ofReal_integral_eq_lintegral_ofReal hXint (Eventually.of_forall hχ0)]
    exact heat_end_minorant x hb₀.le (heat.nonnegativePotentialDomination ε hε) (hFree0 x hx)
  let F x := ENNReal.ofReal (coordinateTrial ε g h x)
  let U := M*ε^(-(d:ℝ)/2)
  have hU : 0<U := by dsimp [U]; positivity
  have hFs (x) (hx : x∉S) : F x=0 := by
    simp [F,Function.notMem_support.mp (fun hp' => hx (hSε hp'))]
  have hFn x : F x≤ENNReal.ofReal U :=
    ENNReal.ofReal_le_ofReal (actual_trial_amplitude g h hε hgN hhN hgBd hhBd x).2
  have hL₁ := trial_end_domination (F:=F) hU hm₁.le hFs hFn hA
  have hL₀ := trial_end_domination (F:=F) hU hm₀.le hFs hFn hB'
  have hFourth : Measurable F := by
    apply ENNReal.measurable_ofReal.comp
    have hh' : Differentiable ℝ (normalizedDilation ε h) := by unfold normalizedDilation; fun_prop
    exact ((hg.continuous.measurable.comp measurable_fst).mul
      (hh'.continuous.measurable.comp measurable_snd)).comp (pairCoordinate d).measurable
  have hSand := actual_heat_pairing_sandwich volume (heat.thirdKernel ε)
    F _ _ (ENNReal.ofReal (m₁/U)) (ENNReal.ofReal (m₀/U)) hFourth
    (heat.measurableKernel ε) hL₁ hL₀ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hMean : c*ε^(-2:ℝ)≤∫ lam,lam ∂heat.spectral ε := by
    rw [heat.spectralForm ε hε]
    exact hR.2
  have hExp := spectral_expectation_bound (heat.spectral ε) (by positivity : 0≤t/3)
    (heat.spectralExpIntegrable ε hε) (heat.spectralFirstIntegrable ε hε) hMean
  have hBound := (ENNReal.ofReal_le_ofReal hExp)
  rw [heat.spectralHeat ε hε] at hBound
  rw [←heat.semigroupThirds ε hε] at hSand
  have hScalar :
      ENNReal.ofReal (m₁*m₀/M^2*(ε^(d:ℝ)*Real.exp (c*t/(3*ε^2)))) =
        (ENNReal.ofReal (m₁/U) * ENNReal.ofReal (m₀/U)) *
          ENNReal.ofReal (Real.exp (c*(t/3)*ε^(-2:ℝ))) := by
    rw [←ENNReal.ofReal_mul (div_nonneg hm₁.le hU.le),
      ←ENNReal.ofReal_mul (mul_nonneg (div_nonneg hm₁.le hU.le) (div_nonneg hm₀.le hU.le))]
    apply congrArg ENNReal.ofReal
    have hpow : (ε^(-(d:ℝ)/2))^2*ε^d=1 := amplitude_square_times_volume d hε
    have hpow' : (ε^(-(d:ℝ)/2))^2*ε^(d:ℝ)=1 := by simpa only [Real.rpow_natCast] using hpow
    have hU₂ : U^2*ε^(d:ℝ)=M^2 := by
      dsimp [U]
      rw [mul_pow,mul_assoc,hpow',mul_one]
    have hx : c*(t/3)*ε^(-2:ℝ)=c*t/(3*ε^2) := by
      rw [Real.rpow_neg hε.le,Real.rpow_two]
      ring
    rw [hx]
    have hInv : (U^2)⁻¹=ε^(d:ℝ)/M^2 := by
      apply (inv_eq_iff_eq_inv).2
      rw [inv_div]
      exact (eq_div_iff (by positivity : ε^(d:ℝ)≠0)).2 hU₂
    have hmul : (m₁/U)*(m₀/U)=(m₁*m₀)*(U^2)⁻¹ := by ring
    rw [hmul,hInv]
    ring
  rw [hScalar]
  exact ((mul_le_mul_left' hBound _).trans hSand).trans (ENNReal.ofReal_le_ofReal hComp)

end MuellerPair
