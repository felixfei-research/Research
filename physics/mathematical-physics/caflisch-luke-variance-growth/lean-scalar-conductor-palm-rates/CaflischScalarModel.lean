import CaflischScalarDisjointRates
import CaflischScalarIsolation

open Set Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology
namespace CaflischScalar
variable {Ω Ψ Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ] [MeasurableSpace Ξ]

noncomputable def scalarVarianceScale (d : ℕ) (T : ℝ) :=
  if d=3 then Real.sqrt T else Real.log T

/-- The fixed raw Poisson normalization and the deterministic scalar
conductor/Green estimates of §§2–4, with their exact common-environment
observer current. The first-projection and shell-rate conclusions are not
components of this interface. -/
structure ScalarConductorInputs (μ : Measure Ω) (ν : Measure Ψ)
    (palm : Measure Ξ) (d : ℕ) where
  coreRate : ℝ
  guardRate : ℝ
  corePos : 0<coreRate
  guardNonneg : 0≤guardRate
  Lcell : ℝ
  theta : ℝ
  Lpos : 0<Lcell
  thetaPos : 0<theta
  thetaLtOne : theta<1
  kappa : ℝ
  delta : ℝ
  kappaPos : 0<kappa
  deltaPos : 0<delta
  deltaSmall : delta≤1/8
  gCoef : ℝ
  errCoef : ℝ
  gradientMoment : ℝ
  gPos : 0<gCoef
  errNonneg : 0≤errCoef
  gradientNonneg : 0≤gradientMoment
  firstR : ℝ
  firstT : ℝ
  U : ℝ→Ξ→ℝ
  rows : ∀ T : ℝ, ScalarMarkedRows μ ν d (markProb coreRate)
  obsMeas : ∀ T, MeasurableSet (rows T).obs
  activityLaw : ∀ T, (μ.prod ν) (rows T).obs=ENNReal.ofReal (activityProb coreRate guardRate)
  independentAcceptedChernoff : ∀ T, BinomialTail (rows T)
    (activityProb coreRate guardRate*markProb coreRate)
    ((activityProb coreRate guardRate*markProb coreRate)/8)
  obs : ℝ→Ω×Ψ→Position d
  population : ℝ→Bool→Ω×Ψ→Finset (Position d)
  scalarVelocity : ℝ→Bool→Ω×Ψ→Position d→ℝ
  actualObserver : ∀ T z, z∈(rows T).obs → obs T z∈population T true z
  actualReadout : ∀ T z, z∈(rows T).obs →
    (rows T).Y z.1 z.2 = scalarVelocity T true z (obs T z)-(∫ ξ,U T ξ ∂palm)
  populationSquareInt : ∀ T b, Integrable (fun z=>
    ∑ x∈population T b z,(scalarVelocity T b z x-(∫ ξ,U T ξ ∂palm))^2) (μ.prod ν)
  observerSquareInt : ∀ T, Integrable (fun z : Ω×Ψ=>
    activeWeight ((rows T).A₀ z.1)*((rows T).Y z.1 z.2)^2) (μ.prod ν)
  particleCampbell : ∀ T,
    theta*Lcell^d*variance (U T) palm =
    (1-markProb coreRate)*(∫ z,∑ x∈population T false z,(scalarVelocity T false z x-(∫ ξ,U T ξ ∂palm))^2 ∂μ.prod ν)+
      markProb coreRate*(∫ z,∑ x∈population T true z,(scalarVelocity T true z x-(∫ ξ,U T ξ ∂palm))^2 ∂μ.prod ν)
  palmCenteredValues : ∀ T, AEStronglyMeasurable (U T) palm
  momentUpper : ∃ C>0, ∀ᶠ T : ℝ in atTop, (∫ ξ,(U T ξ)^2 ∂palm)≤C*scalarVarianceScale d T
  ghost : ℝ→Ω×Ψ→Lattice d→Position d
  green : ℝ→Ω×Ψ→Position d→ℝ
  gradientLocal : ℝ→Ω×Ψ→Lattice d→ℝ
  meanLocal : ℝ→Ω×Ψ→Lattice d→ℝ
  meanMoment : ℝ→ℝ
  meanMomentNonneg : ∀ T,0≤meanMoment T
  meanMomentVanish : Tendsto meanMoment atTop (𝓝 0)
  localGradientInt : ∀ T, HasRemovalIntegrals (rows T) (gradientLocal T)
  localMeanInt : ∀ T, HasRemovalIntegrals (rows T) (meanLocal T)
  localGradientBound : ∀ T≥firstT, ∀ j, (∫ z,whenAbsent (rows T) (gradientLocal T) j z ∂μ.prod ν)≤gradientMoment
  localMeanBound : ∀ T≥firstT, ∀ j, (∫ z,whenAbsent (rows T) (meanLocal T) j z ∂μ.prod ν)≤meanMoment T
  obsCore : ∀ T z, z∈(rows T).obs → ‖obs T z‖≤1
  ghostCore : ∀ T z j, ‖ghost T z j-gridPoint Lcell j‖≤1
  greenNonneg : ∀ T z, z∈(rows T).obs → ∀ x,0≤green T z x
  greenInt : ∀ T J, Integrable ((rows T).greenCharge (green T) (ghost T) J) (μ.prod ν)
  plateau : ∀ T≥firstT, ∀ R≥firstR, R≤kappa*Real.sqrt T →
    ∀ z∈(rows T).obs,∃ x,(R≤‖x-obs T z‖ ∧ ‖x-obs T z‖≤2*R) ∧
      ∀ y,‖y-x‖≤delta*R → gCoef/R^(d-2)≤green T z y
  insertError : ∀ T≥firstT, ∀ R≥firstR, R≤kappa*Real.sqrt T → R≤T →
    ∀ z,∀ j∈physicalShell d (shellCeiling Lcell R) Lcell R,
      z∈(rows T).obs → (rows T).accepted z j=true →
      (1-theta)⁻¹*green T z (ghost T z j) -
        (errCoef/R^(d-1))*gradientLocal T (z.1,((rows T).L z.1).setBit j false z.2) j -
        (errCoef/R^(d-2))*meanLocal T (z.1,((rows T).L z.1).setBit j false z.2) j ≤
          (rows T).Y z.1 (((rows T).L z.1).setBit j false z.2)-(rows T).Y z.1 z.2

theorem ScalarConductorInputs.campbell
    {μ : Measure Ω} {ν : Measure Ψ} [SFinite μ] [SFinite ν]
    {palm : Measure Ξ} {d : ℕ} (H : ScalarConductorInputs μ ν palm d) (T : ℝ) :
    (markProb H.coreRate)*(∫ ω,activeWeight ((H.rows T).A₀ ω)*(∫ z,((H.rows T).Y ω z)^2 ∂ν) ∂μ) ≤
      H.theta*H.Lcell^d*variance (H.U T) palm := by
  let p := markProb H.coreRate
  obtain ⟨hp,hp1,_,_⟩ := poisson_core_exact_activity H.corePos H.guardNonneg
  have h₁ : ∀ z : Ω×Ψ,activeWeight ((H.rows T).A₀ z.1)*((H.rows T).Y z.1 z.2)^2 ≤
      ∑ x∈H.population T true z,(H.scalarVelocity T true z x-(∫ ξ,H.U T ξ ∂palm))^2 := by
    intro z
    by_cases ho : z∈(H.rows T).obs
    · have ho' : (H.rows T).A₀ z.1=true := ho
      rw [H.actualReadout T z ho]
      simp only [activeWeight,ho',if_true,one_mul]
      exact Finset.single_le_sum (f:=fun x : Position d=>(H.scalarVelocity T true z x-(∫ ξ,H.U T ξ ∂palm))^2) (fun x _=>sq_nonneg _) (H.actualObserver T z ho)
    · have ho' : (H.rows T).A₀ z.1≠true := ho
      simp only [activeWeight,if_neg ho',zero_mul]
      exact Finset.sum_nonneg (fun x _=>sq_nonneg _)
  have h := integral_mono (H.observerSquareInt T) (H.populationSquareInt T true) h₁
  rw [integral_prod _ (H.observerSquareInt T)] at h
  simp only [integral_const_mul] at h
  have hC := H.particleCampbell T
  have hP := mul_le_mul_of_nonneg_left h hp.le
  have hNone : 0≤(1-markProb H.coreRate)*(∫ z,∑ x∈H.population T false z,
      (H.scalarVelocity T false z x-(∫ ξ,H.U T ξ ∂palm))^2 ∂μ.prod ν) :=
    mul_nonneg (sub_nonneg.mpr hp1.le) (integral_nonneg (fun z=>Finset.sum_nonneg fun _ _=>sq_nonneg _))
  linarith only [hP,hC,hNone]


theorem shell_count_error_eventual {d : ℕ} (hd : 0<d) {L δ a c : ℝ}
    (hL : 0<L) (hδ : 0<δ) (ha : 0<a) (hc : 0<c) :
    ∀ᶠ R : ℝ in atTop, (((2*meshCeiling d L δ+1)^d:ℕ):ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (-c*((cellWidth d L δ R:ℝ)^d))) ≤ ENNReal.ofReal (a/2) := by
  let K : ℕ := (2*meshCeiling d L δ+1)^d
  let b := cellScale d L δ
  have hb : 0<b := by
    have hd' : 0<(d:ℝ) := by exact_mod_cast hd
    unfold b cellScale
    positivity
  filter_upwards [eventually_ge_atTop (2/b),eventually_ge_atTop ((K:ℝ)/((a/2)*(c*(b/2))))] with R hR hLarge
  have hR0 : 0<R := (div_pos (by norm_num) hb).trans_le hR
  have hRb := (div_le_iff₀ hb).mp hR
  let m := cellWidth d L δ R
  have hmL : b*R/2≤(m:ℝ) := by
    have he := Nat.lt_floor_add_one (b*R)
    change b*R<(m:ℝ)+1 at he
    linarith
  have hm1 : 1≤(m:ℝ) := by linarith
  have hmD : (m:ℝ)≤(m:ℝ)^d := by
    simpa using pow_le_pow_right₀ hm1 (show 1≤d by omega)
  have he : (K:ℝ) ≤ (a/2)*Real.exp (c*(m:ℝ)^d) := by
    have h := (div_le_iff₀ (show 0<(a/2)*(c*(b/2)) by positivity)).mp hLarge
    have h₁ := mul_le_mul_of_nonneg_left (hmL.trans hmD) hc.le
    have h₂ := Real.add_one_le_exp (c*(m:ℝ)^d)
    have hu := mul_le_mul_of_nonneg_left (show (c*b/2)*R≤Real.exp (c*(m:ℝ)^d) by linarith) (show 0≤a/2 by positivity)
    nlinarith only [h,hu]
  have hv : (K:ℝ)*Real.exp (-c*(m:ℝ)^d)≤a/2 := by
    rw [neg_mul,Real.exp_neg,←div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr he
  change (K:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-c*(m:ℝ)^d))≤_
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hv

end CaflischScalar
