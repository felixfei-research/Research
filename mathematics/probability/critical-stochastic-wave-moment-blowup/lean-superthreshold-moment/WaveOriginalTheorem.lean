import WaveGrowingDual
import WaveThresholdAlgebra
import Mathlib.Analysis.Calculus.ContDiff.Basic
open BCCCloud MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace CriticalWave

noncomputable def kineticEnergy (g : WaveTest) := ∫ z,‖fderiv ℝ g.val z‖^2
noncomputable def quarticMass (g : WaveTest) := ∫ z,(g z)^4
noncomputable def quarticNorm (g : WaveTest) := Real.sqrt (quarticMass g)

structure NormalizedProfile extends WaveTest where
  smooth : ContDiff ℝ ⊤ val
  normalized : noiseEnergy toWaveTest=1

noncomputable def profileScores : Set ℝ :=
  range (fun g : NormalizedProfile => quarticNorm g.toWaveTest-kineticEnergy g.toWaveTest/2)

theorem test_has_ordinary_bound (g : WaveTest) :
    ∃ C>0,∀ x,0≤g x ∧ g x≤C := by
  obtain ⟨C,hC⟩ := g.compact.bddAbove_image (f:=g.val) g.continuous.continuousOn
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),fun x => ⟨g.nonneg _,?_⟩⟩
  by_cases hh : x∈tsupport g.val
  · exact (hC (mem_image_of_mem g.val hh)).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hh]
    exact zero_le_one.trans (le_max_right _ _)

theorem normalized_profile_nonzero (g : NormalizedProfile) : ∃ x,g.toWaveTest x≠0 := by
  by_contra! h
  have hF : noiseEnergy g.toWaveTest=0 := by simp [noiseEnergy,h]
  linarith [g.normalized]

theorem profile_mass_positive (g : NormalizedProfile) : 0<∫ z,g.toWaveTest z := by
  obtain ⟨x,hx⟩ := normalized_profile_nonzero g
  exact g.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero g.compact g.nonneg hx

theorem quarticMass_positive (g : NormalizedProfile) : 0<quarticMass g.toWaveTest := by
  obtain ⟨x,hx⟩ := normalized_profile_nonzero g
  have hc : Continuous (fun z=>g.toWaveTest z^4) := g.continuous.pow _
  have hS : HasCompactSupport (fun z=>g.toWaveTest z^4) := g.compact.comp_left (g:=fun y : ℝ => y^4) (by norm_num)
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hS (fun _ => by positivity) (pow_ne_zero _ hx)

noncomputable def profileTilt (g : NormalizedProfile) {s : ℝ} (hs : 0≤s) : WaveTest where
  val z := (s/quarticNorm g.toWaveTest)*(g.toWaveTest z)^2
  continuous := continuous_const.mul (g.continuous.pow _)
  compact := (g.compact.comp_left (g:=fun y : ℝ => y^2) (by norm_num)).mul_left
  nonneg z := mul_nonneg (div_nonneg hs (Real.sqrt_nonneg _)) (sq_nonneg _)

theorem profileTilt_norm_exact (g : NormalizedProfile) {s : ℝ} (hs : 0≤s) :
    noiseEnergy (profileTilt g hs)=s^2 := by
  have hQ := quarticMass_positive g
  unfold noiseEnergy
  change (∫ z,(s/quarticNorm g.toWaveTest*(g.toWaveTest z)^2)^2)=s^2
  simp_rw [mul_pow,show ∀ x : ℝ, (x^2)^2=x^4 by intro; ring]
  rw [integral_const_mul,← quarticMass,div_pow,quarticNorm,Real.sq_sqrt hQ.le]
  field_simp [hQ.ne']

theorem profileTilt_potential_exact (g : NormalizedProfile) {s theta : ℝ} (hs : 0≤s) :
    (∫ z,(g.toWaveTest z)^2*(Real.sqrt theta*profileTilt g hs z))=
    Real.sqrt theta*s*quarticNorm g.toWaveTest := by
  have hQ := quarticMass_positive g
  have hL : 0<quarticNorm g.toWaveTest := Real.sqrt_pos.2 hQ
  have he : ∀ z : R3,(g.toWaveTest z)^2*(Real.sqrt theta*profileTilt g hs z)=
      (Real.sqrt theta*s/quarticNorm g.toWaveTest)*(g.toWaveTest z)^4 := by
    intro z
    change (g.toWaveTest z)^2*(Real.sqrt theta*(s/quarticNorm g.toWaveTest*(g.toWaveTest z)^2))=_
    ring
  simp_rw [he]
  rw [integral_const_mul,← quarticMass]
  have h2 : quarticNorm g.toWaveTest^2=quarticMass g.toWaveTest := Real.sq_sqrt hQ.le
  rw [← h2]
  field_simp [hL.ne']

/-- Classical representation of the actual normalized vector's spectral
measure of Δ+V and equality with the physical L² velocity Duhamel solution.
The positive mass, exponential pointwise growth and optimized threshold
are not among these inputs. -/
structure SpectralWaveOfProfile (g : NormalizedProfile) (V : R3→ℝ) (M : ℝ) where
  law : Measure ℝ
  mass : IsProbabilityMeasure law
  upper : ∀ᵐ s ∂law,s≤M
  meanInt : Integrable id law
  correctRayleigh : (∫ s,s ∂law) = (∫ z,(g.toWaveTest z)^2*V z)-kineticEnergy g.toWaveTest
  velInt : ∀ T≥0,Integrable (fun x => g.toWaveTest x*(∑' n,velocityIter V g.toWaveTest n (T,x))) volume
  physicalWave : ∀ T≥0, Integrable (waveMultiplier T) law ∧
    (∫ x,g.toWaveTest x*(∑' n,velocityIter V g.toWaveTest n (T,x)))= ∫ s,waveMultiplier T s ∂law

theorem strictly_above_time_yields_shape {theta p t M : ℝ} (hθ : 0<theta) (hp : 1<p)
    (hM : 0<M) (ht : Real.sqrt 2/(theta*(p-1)*Real.sqrt M)<t) :
    2/(t*theta*(p-1))^2 < M := by
  have hP : 0<p-1 := by linarith
  have hD : 0<theta*(p-1)*Real.sqrt M := by positivity
  have ht0 : 0<t := (div_pos (by positivity) hD).trans ht
  have htD : 0<t*theta*(p-1) := by positivity
  have h := (div_lt_iff₀ hD).1 ht
  have h' : Real.sqrt 2 < (t*theta*(p-1))*Real.sqrt M := by convert h using 1; ring
  have h2 := pow_lt_pow_left₀ h' (Real.sqrt_nonneg _) (by norm_num : 2≠0)
  rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),mul_pow,Real.sq_sqrt hM.le] at h2
  exact (div_lt_iff₀ (sq_pos_of_pos htD)).2 (by linarith)

theorem actual_critical_wave_superthreshold {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : ℝ→R3→ℕ→Ω→ℝ} {theta p t mathcalM : ℝ}
    (W : WickWaveInput μ theta U) (hθ : 0<theta) (hp : 2≤p)
    (hM : 0<mathcalM) (hSobolevDensity : mathcalM=sSup profileScores) (hBound : BddAbove profileScores)
    (hNonempty : Nonempty NormalizedProfile)
    (hKineticPos : ∀ g : NormalizedProfile,0<kineticEnergy g.toWaveTest)
    (hSpectral : ∀ (g : NormalizedProfile) (h : WaveTest) (M : ℝ),
      (∀ x,Real.sqrt theta*h x≤M) → Nonempty (SpectralWaveOfProfile g (fun z=>Real.sqrt theta*h z) M))
    (ht : Real.sqrt 2/(theta*(p-1)*Real.sqrt mathcalM)<t) (x : R3) :
    Tendsto (fun N => normP μ (U t x N) p) atTop atTop := by
  have hp1 : 1<p := by linarith
  have hp2 : 0<p-1 := by linarith
  have ht0 : 0<t := (div_pos (by positivity) (by positivity)).trans ht
  have hShape := strictly_above_time_yields_shape hθ hp1 hM ht
  have hsN : profileScores.Nonempty := Set.range_nonempty _
  rw [hSobolevDensity,lt_csSup_iff hBound hsN] at hShape
  obtain ⟨_,⟨g,rfl⟩,hTest⟩ := hShape
  let q := kineticEnergy g.toWaveTest
  let ell := quarticNorm g.toWaveTest
  have hq : 0<q := hKineticPos g
  have hell : 0<ell := Real.sqrt_pos.2 (quarticMass_positive g)
  have hS : 2/(t*theta*(p-1))^2<shapeMax ell q :=
    hTest.trans_le (by simpa [variationalShape,ell,q] using exact_profile_shape_max hell hq (u:=1) (by norm_num))
  obtain ⟨lam,hlam,hLam,hRate⟩ := normalized_test_rate_opens hell hq hθ hp1 hM ht hS
  let s := 4*q/(3*Real.sqrt theta*ell)
  have hsr : 0<s := by dsimp [s]; positivity
  let h := profileTilt g hsr.le
  obtain ⟨H,hH,hHb⟩ := test_has_ordinary_bound h
  obtain ⟨C,hC,hCb⟩ := test_has_ordinary_bound g.toWaveTest
  let M := max lam (Real.sqrt theta*H)
  have hV (x : R3) : 0≤Real.sqrt theta*h x ∧ Real.sqrt theta*h x≤M :=
    ⟨mul_nonneg (Real.sqrt_nonneg _) (hHb _).1,
      (mul_le_mul_of_nonneg_left (hHb _).2 (Real.sqrt_nonneg _)).trans (le_max_right _ _)⟩
  obtain ⟨Sp⟩ := hSpectral g h M (fun z => (hV z).2)
  letI := Sp.mass
  have hMean : lam<∫ s,s ∂Sp.law := by
    rw [Sp.correctRayleigh,profileTilt_potential_exact]
    have hr : Real.sqrt theta*s*ell-q=q/3 := by
      dsimp [s]
      field_simp [hell.ne', (Real.sqrt_pos.2 hθ).ne']
      ring
    change lam<Real.sqrt theta*s*ell-q
    rwa [hr]
  have hGrowth := actual_positive_wave_growth hlam (le_max_left _ _) hC
    (continuous_const.mul h.continuous) g.continuous hV hCb
    (g.continuous.integrable_of_hasCompactSupport g.compact) (profile_mass_positive g)
    Sp.upper Sp.meanInt hMean Sp.velInt Sp.physicalWave
  refine actual_growing_tilt_divergence W h x hθ hp1 ht0 hlam (fun z=>(hV z).2) ?_ hGrowth
  change noiseEnergy (profileTilt g hsr.le)/(2*(p-1)) < _
  rwa [profileTilt_norm_exact]

end CriticalWave
