import XuStrictKilled
import XuGeneratorChain
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Set Filter Topology MeasureTheory
open scoped BigOperators ENNReal
namespace XuSchwarz
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

noncomputable def scalarLogA (H : ℝ→ℝ) (a u : ℝ) : ℝ :=
  deriv (fun b=>Real.log (pairHarmonicTwo H b u)) a

noncomputable def scalarLogV (H : ℝ→ℝ) (a u : ℝ) : ℝ :=
  deriv (fun w=>Real.log (pairHarmonicTwo H a w)) u

noncomputable def scalarLogVV (H : ℝ→ℝ) (a u : ℝ) : ℝ :=
  deriv (scalarLogV H a) u

theorem scalar_log_V_exact {H : ℝ→ℝ} (hD : Differentiable ℝ H) (hH : ∀ u,0<H u)
    {a : ℝ} (ha : 0<a) (u : ℝ) :
    scalarLogV H a u=(actualPairSlopeTwo H a u)⁻¹ := by
  let A := a/Real.sqrt 2
  have hA : 0<A := by dsimp [A]; positivity
  have hAp : 0<A^(1/3:ℝ) := Real.rpow_pos_of_pos hA _
  have hAh : 0<A^(1/6:ℝ) := Real.rpow_pos_of_pos hA _
  have hS : (0:ℝ)<Real.sqrt 2 := by positivity
  have hIn := (((hasDerivAt_id u).div_const (Real.sqrt 2)).div_const (A^(1/3:ℝ)))
  have hd := (((hD ((u/Real.sqrt 2)/(A^(1/3:ℝ)))).hasDerivAt.comp u hIn).const_mul (A^(1/6:ℝ)))
  have hPair : HasDerivAt (pairHarmonicTwo H a)
      (A^(1/6:ℝ)*(deriv H ((u/Real.sqrt 2)/(A^(1/3:ℝ)))*(1/Real.sqrt 2 / (A^(1/3:ℝ))))) u := hd
  have hp : 0<pairHarmonicTwo H a u := by
    change 0<A^(1/6:ℝ)*H ((u/Real.sqrt 2)/(A^(1/3:ℝ)))
    exact mul_pos hAh (hH _)
  unfold scalarLogV actualPairSlopeTwo
  rw [(hPair.log hp.ne').deriv,hPair.deriv,inv_div]

noncomputable def actualPhysicalGenerator (h : ℝ×ℝ→ℝ) (H : ℝ→ℝ) (x v : Walkers N) : ℝ :=
  thirdProduct h x v*
      logProductGenerator v
        (fun p=>scalarLogA H (x p.2-x p.1) (v p.2-v p.1))
        (fun p=>scalarLogV H (x p.2-x p.1) (v p.2-v p.1))
        (fun p=>scalarLogVV H (x p.2-x p.1) (v p.2-v p.1))

theorem actual_physical_generator_eq {h : ℝ×ℝ→ℝ} {H : ℝ→ℝ} (hD : Differentiable ℝ H) (hH : ∀ u,0<H u)
    (hScalarHarmonic : ∀ a u,0<a→u*scalarLogA H a u+scalarLogVV H a u+(scalarLogV H a u)^2=0)
    (x v : Walkers N) (hx : StrictMono x) :
    actualPhysicalGenerator h H x v=productCrossDrift h H x v := by
  unfold actualPhysicalGenerator productCrossDrift
  have hCollapse := actual_product_generator_algebra v
    (fun p=>scalarLogA H (x p.2-x p.1) (v p.2-v p.1))
    (fun p=>scalarLogV H (x p.2-x p.1) (v p.2-v p.1))
    (fun p=>scalarLogVV H (x p.2-x p.1) (v p.2-v p.1))
    (fun p hp=>hScalarHarmonic _ _ (sub_pos.mpr (hx ((Finset.mem_filter.mp hp).2))))
  rw [hCollapse]
  congr 1
  unfold crossGenerator
  apply Finset.sum_congr rfl
  intro P hp
  have hh := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1)
  dsimp only
  rw [scalar_log_V_exact hD hH (sub_pos.mpr (hx ((Finset.mem_filter.mp hh.1).2))),
    scalar_log_V_exact hD hH (sub_pos.mpr (hx ((Finset.mem_filter.mp hh.2).2)))]

-- The -pG contribution comes from the exact homogeneity degree,
-- canceled by the explicit exponential in the stopped process.
noncomputable def stoppedPhysicalDrift (h : ℝ×ℝ→ℝ) (H : ℝ→ℝ)
    (x v : Walkers N) (B : ℝ→Walkers N) (t : ℝ) : ℝ :=
  let X := lampertiX x v B t
  let Y := lampertiV v B t
  Real.exp (pairCountExponent N*t)*
    ((actualPhysicalGenerator h H X Y-pairCountExponent N*thirdProduct h X Y)+
      pairCountExponent N*thirdProduct h X Y)

theorem stoppedPhysicalDrift_exact {h : ℝ×ℝ→ℝ} {H : ℝ→ℝ} (hD : Differentiable ℝ H) (hH : ∀ u,0<H u)
    (hScalarHarmonic : ∀ a u,0<a→u*scalarLogA H a u+scalarLogVV H a u+(scalarLogV H a u)^2=0)
    (x v : Walkers N) (B : ℝ→Walkers N) (t : ℝ) (hx : StrictMono (lampertiX x v B t)) :
    stoppedPhysicalDrift h H x v B t=martingaleDrift h H x v B t := by
  unfold stoppedPhysicalDrift martingaleDrift
  dsimp only
  rw [actual_physical_generator_eq hD hH hScalarHarmonic _ _ hx]
  simp only [sub_add_cancel]

theorem convertStoppedOU (μ : Measure Ω) {h : ℝ×ℝ→ℝ} {H : ℝ→ℝ}
    (hD : Differentiable ℝ H) (hH : ∀ u,0<H u)
    (hScalarHarmonic : ∀ a u,0<a→u*scalarLogA H a u+scalarLogVV H a u+(scalarLogV H a u)^2=0)
    (x v : Walkers N) (B : Ω→ℝ→Walkers N) (s : ℝ) (T : Ω→ℝ)
    (Tn : ℕ→Ω→ℝ) (cap : Ω→ℝ)
    (raw : StoppedOU μ h H x v B s T Tn cap (fun ω=>stoppedPhysicalDrift h H x v (B ω))) :
    StoppedOU μ h H x v B s T Tn cap (fun ω=>martingaleDrift h H x v (B ω)) := by
  have hEq : ∀ᵐ ω ∂μ,∀ n,∀ t∈Set.uIcc (0:ℝ) (Tn n ω),
      stoppedPhysicalDrift h H x v (B ω) t=martingaleDrift h H x v (B ω) t := by
    filter_upwards [raw.localizedInterior,raw.positiveFirstStop,raw.monotoneStops] with ω hI hz hM
    intro n t ht
    rw [Set.uIcc_of_le (hz.le.trans (hM (Nat.zero_le n)))] at ht
    exact stoppedPhysicalDrift_exact hD hH hScalarHarmonic x v (B ω) t (hI n t ht)
  refine ⟨raw.path,raw.terminalMeasurable,raw.capBound,raw.capMoments,raw.positiveFirstStop,
    raw.monotoneStops,raw.localizedInterior,?_,?_,?_⟩
  · filter_upwards [raw.localizedDriftTimeIntegrable,hEq] with ω hi he
    intro n
    exact (hi n).congr (fun t ht=>he n t (Set.uIoc_subset_uIcc ht))
  · intro n
    exact (raw.localizedDriftIntegrable n).congr (hEq.mono fun ω he=>intervalIntegral.integral_congr (he n))
  · intro n
    rw [raw.stoppedIto n]
    congr 1
    exact integral_congr_ae (hEq.mono fun ω he=>intervalIntegral.integral_congr (he n))

abbrev WalkerState (N : ℕ) := Walkers N × Walkers N

noncomputable def KilledOU (μ : Measure Ω) (h : ℝ×ℝ→ℝ) (B : Ω→ℝ→Walkers N)
    (s : ℝ) (z : WalkerState N) : ℝ :=
  ∫ ω,killedTerminal h z.1 z.2 (B ω) s ∂μ

theorem strict_xu_schwarz_persistence_exponent
    (μ : Measure Ω) [IsProbabilityMeasure μ] {h : ℝ×ℝ→ℝ} {H : ℝ→ℝ}
    (hs : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) H) (hH : ∀ u,0<H u)
    (hm : Monotone H) (ode : scalarODE H) (profile : TricomiProfile H)
    (hN : 3≤N) (hExact : ∀ a u,0<a→h (a,u)=pairHarmonicTwo H a u)
    (hScalarHarmonic : ∀ a u,0<a→u*scalarLogA H a u+scalarLogVV H a u+(scalarLogV H a u)^2=0)
    (hCont : ContinuousOn h {p | 0≤p.1}) (hzero : ∀ u≤0,h (0,u)=0)
    (hGrowth : ∃ C≥0,∃ k : ℕ,∀ a u,0≤a→|h (a,u)|≤C*(1+|a|+|u|)^k)
    (B : Ω→ℝ→Walkers N) (ν : Measure (WalkerState N)) (θν : ℝ)
    {s : ℝ} (hs0 : 0<s)
    (hFull : ∀ᵐ z ∂ν,StrictMono z.1) (hν : 0<ν Set.univ)
    (hStop : ∀ z : WalkerState N,StrictMono z.1→∃ T Tn cap,
      StoppedOU μ h H z.1 z.2 B s T Tn cap (fun ω=>stoppedPhysicalDrift h H z.1 z.2 (B ω)))
    (hGint : Integrable (fun z : WalkerState N=>thirdProduct h z.1 z.2) ν)
    (hKgint : Integrable (KilledOU μ h B s) ν)
    (hLeft : (∫ z,KilledOU μ h B s z ∂ν) =
      Real.exp (-θν*s)*(∫ z : WalkerState N,thirdProduct h z.1 z.2 ∂ν)) :
    θν < (N:ℝ)*((N:ℝ)-1)/8 := by
  have hplus : ∀ a u,0<a→0<h (a,u) := by
    intro a u ha
    rw [hExact a u ha]
    unfold pairHarmonicTwo pairHarmonic
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (hH _)
  have hPos : ∀ᵐ z ∂ν, Real.exp (-pairCountExponent N*s)*thirdProduct h z.1 z.2<KilledOU μ h B s z := by
    filter_upwards [hFull] with z hz
    obtain ⟨T,Tn,cap,hRaw⟩ := hStop z hz
    exact actual_killed_semigroup_strict μ hs hH hm ode profile hplus hN hCont hzero hGrowth z.1 z.2 B hs0 T Tn cap
      (convertStoppedOU μ (hs.differentiable (by simp)) hH hScalarHarmonic z.1 z.2 B s T Tn cap hRaw)
  let G := fun z : WalkerState N=>thirdProduct h z.1 z.2
  let c := Real.exp (-pairCountExponent N*s)
  have hg0ae : ∀ᵐ z ∂ν,0<G z := hFull.mono fun z hz=>lamperti_product_positive h _ _ hz hplus
  have hg0 : 0<∫ z,G z ∂ν := by
    apply (integral_pos_iff_support_of_nonneg_ae (hg0ae.mono fun _ h=>h.le) hGint).2
    have he : ν (Function.support G)=ν Set.univ := measure_congr (ae_eq_univ.2 (hg0ae.mono fun _ h=>h.ne'))
    rwa [he]
  have hd : Integrable (fun z=>KilledOU μ h B s z-c*G z) ν := hKgint.sub (hGint.const_mul c)
  have hd0 : ∀ᵐ z ∂ν,0<KilledOU μ h B s z-c*G z := hPos.mono fun _ h=>sub_pos.mpr h
  have hi : 0<∫ z,KilledOU μ h B s z-c*G z ∂ν := by
    apply (integral_pos_iff_support_of_nonneg_ae (hd0.mono fun _ h=>h.le) hd).2
    have he : ν (Function.support (fun z=>KilledOU μ h B s z-c*G z))=ν Set.univ :=
      measure_congr (ae_eq_univ.2 (hd0.mono fun _ h=>h.ne'))
    rwa [he]
  rw [integral_sub hKgint (hGint.const_mul c),integral_const_mul,hLeft] at hi
  have Hc : c < Real.exp (-θν*s) := (mul_lt_mul_right hg0).1 (sub_pos.mp hi)
  have hc' : -pairCountExponent N*s < -θν*s := Real.exp_lt_exp.mp Hc
  have hθ : θν < pairCountExponent N := by
    by_contra! Hθ
    nlinarith [mul_nonneg hs0.le (show 0≤θν-pairCountExponent N by linarith)]
  exact hθ

end XuSchwarz
