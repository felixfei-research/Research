import CaflischPhysicalGrid
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace CaflischStokes
variable {H Ω Ξ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] [MeasurableSpace Ξ]

structure ActualPalmInputs (μ : Measure Ω) (palm uniform : Measure Ξ)
    {d m : ℕ} {L b p s : ℝ} (A : ActualStokesCore (H:=H) μ d m L b p s)
    (κ κmax meanBound dom : ℝ) where
  V : Ξ → ℝ
  fluidFraction : Ξ → ℝ
  conditional : Ω → Grid d m → Measure Ξ
  centeredY : Ω → Grid d m → Ξ → ℝ
  centeredCoin : Ω → Grid d m → Grid d m → Ξ → ℝ
  conditionalInfluence : Ω → Grid d m → Grid d m → ℝ
  νp : MemLp V 2 palm
  νu : MemLp V 2 uniform
  fractionMeas : AEStronglyMeasurable fluidFraction palm
  fractionBounds : ∀ᵐ x ∂palm, 0 ≤ fluidFraction x ∧ fluidFraction x ≤ 1
  meanBounded : |∫ x,V x ∂palm| ≤ meanBound
  densityUpper : κ ≤ κmax
  samplingDominance : palm ≤ ENNReal.ofReal dom • uniform
  centered_rowLp : ∀ x i, MemLp (centeredY x i) 2 (conditional x i)
  conditional_coinLp : ∀ x i j, MemLp (centeredCoin x i j) 2 (conditional x i)
  independent_coinMoments : ∀ x i j k,
    (∫ u,centeredCoin x i j u*centeredCoin x i k u ∂conditional x i) =
      if j=k then 1 else 0
  first_coinMoment : ∀ x i j,
    (∫ u,centeredCoin x i j u*centeredY x i u ∂conditional x i) =
        Real.sqrt (p*(1-p))*conditionalInfluence x i j
  influenceLp : ∀ i j, MemLp (fun x => conditionalInfluence x i j) 2 μ
  row_costLp : ∀ i, Integrable (fun x => ∫ u,(centeredY x i u)^2 ∂conditional x i) μ
  sameInfluences : ∀ i j, A.D i j = ∫ x,conditionalInfluence x i j ∂μ
  marked_sampling_cost : p*(∑ i, ∫ x, ∫ u,(centeredY x i u)^2 ∂conditional x i ∂μ) ≤
    κ*L^d*variance (fun x => fluidFraction x*V x) palm

theorem actual_palm_force_propagation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (palm uniform : Measure Ξ) [IsProbabilityMeasure palm] [IsProbabilityMeasure uniform]
    {d m : ℕ} {L b p s κ κmax M Dom lower : ℝ}
    (A : ActualStokesCore (H:=H) μ d m L b p s) (P : ActualPalmInputs μ palm uniform A κ κmax M Dom)
    (hL : 0 < L) (hp : 0 < p) (hpp : p < 1) (hdens : 0 < κmax)
    (hM : 0 ≤ M) (hDom : 0 < Dom)
    (hFrob : lower*L^d ≤ frob A.D)
    (hLarge : 4*M^2 ≤ p^2*(1-p)*lower/κmax) :
    p^2*(1-p)*lower/(4*κmax) ≤ variance P.V palm ∧
      p^2*(1-p)*lower/(4*κmax*Dom) ≤ variance P.V uniform := by
  let W (x) := P.fluidFraction x*P.V x
  let q := p^2*(1-p)
  have hq : 0 < q := mul_pos (sq_pos_of_pos hp) (sub_pos.mpr hpp)
  have hbit := palm_bit_influence_variance μ palm W
    (P.νp.of_le (P.fractionMeas.mul P.νp.aestronglyMeasurable) (by
      filter_upwards [P.fractionBounds] with x hx
      simp only [W,Real.norm_eq_abs,abs_mul,abs_of_nonneg hx.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx.2)))
    p κ (L^d) hp hpp P.conditional P.centeredY P.centeredCoin P.conditionalInfluence A.D
    P.centered_rowLp P.conditional_coinLp P.independent_coinMoments P.first_coinMoment
    P.influenceLp P.row_costLp P.sameInfluences P.marked_sampling_cost
  have h₁ := (mul_le_mul_of_nonneg_left hFrob hq.le).trans hbit
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right P.densityUpper
      (pow_nonneg hL.le d)) (variance_nonneg W palm)
  have hW : q*lower/κmax ≤ variance W palm := by
    apply (div_le_iff₀ hdens).2
    apply le_of_mul_le_mul_right _ (pow_pos hL d)
    calc
      _ = q*(lower*L^d) := by ring
      _ ≤ κ*L^d*variance W palm := h₁
      _ ≤ κmax*L^d*variance W palm := h₂
      _ = _ := by ring
  have hT := physical_backflow_variance palm P.fluidFraction P.V P.fractionMeas
    P.fractionBounds P.νp
  have hM₂ : (∫ x,P.V x ∂palm)^2 ≤ M^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) P.meanBounded 2
  have hb : q*lower/(4*κmax) ≤ variance P.V palm := by
    rw [show q*lower/(4*κmax) = q*lower/κmax/4 by ring]
    dsimp [q,W] at *
    linarith only [hW,hT,hM₂,hLarge]
  refine ⟨hb,?_⟩
  have hdom := palm_dominated_variance palm uniform P.V P.νp P.νu hDom.le P.samplingDominance
  change q*lower/(4*κmax*Dom) ≤ variance P.V uniform
  rw [show q*lower/(4*κmax*Dom) = (q*lower/(4*κmax))/Dom by ring]
  apply (div_le_iff₀ hDom).2
  simpa only [mul_comm Dom] using hb.trans hdom

noncomputable def stokesLowerCoeff (b p s gridDensity trialC : ℝ) : ℝ :=
  4*(b*rateC s gridDensity trialC/(2*p^2))^2

theorem actual_stokes_palm_linear_d3
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (palm uniform : Measure Ξ) [IsProbabilityMeasure palm] [IsProbabilityMeasure uniform]
    {m : ℕ} {L b p s κ κmax M Dom : ℝ}
    (A : ActualStokesCore (H:=H) μ 3 m L b p s)
    (P : ActualPalmInputs μ palm uniform A κ κmax M Dom)
    (e : Fin 3 → ℝ) (he : ∑ i, (e i)^2 = 1)
    {trialC errorC gridDensity c : ℝ}
    (hm : 0 < m) (hmL : (m:ℝ) ≤ L) (hL : 1 ≤ L) (hb : 0 < b)
    (hp : 0 < p) (hpp : p < 1) (hs : 0 < s) (hdens : 0 < κmax)
    (hM : 0 ≤ M) (hDom : 0 < Dom)
    (htrial : 0 < trialC) (herror : 0 ≤ errorC) (hgrid : 0 < gridDensity)
    (hdensL : gridDensity*L^3 ≤ (m:ℝ)^3)
    (hNyquist : 2*c*Real.sqrt L < m) (hcutoff : 1 ≤ c*Real.sqrt L)
    (hlocal : errorC*c*Real.sqrt L/L ≤ 3/32)
    (hcut : (A.G/2+A.R/2+A.Cdiag)*c^2 ≤ b*rateC s gridDensity trialC/2)
    (mode : ∀ k : Fin 3 → ℤ, 0 < length k → length k ≤ c*Real.sqrt L →
      |align e k| ≤ (3/4)*length k → FlattenedMode μ A e k trialC errorC)
    (hLarge : 4*M^2 ≤ p^2*(1-p)*(stokesLowerCoeff b p s gridDensity trialC*L)/κmax) :
    p^2*(1-p)*(stokesLowerCoeff b p s gridDensity trialC*L)/(4*κmax) ≤ variance P.V palm ∧
      p^2*(1-p)*(stokesLowerCoeff b p s gridDensity trialC*L)/(4*κmax*Dom) ≤ variance P.V uniform := by
  let K := b*rateC s gridDensity trialC/(2*p^2)
  have hK : 0 ≤ K := by dsimp [K,rateC]; positivity
  have hF := frobenius_growth_3 hm hmL (lt_of_lt_of_le zero_lt_one hL) hK hNyquist hcutoff e he
    A.phase A.D A.diagonal (fun k hk hz he' =>
      actual_stokes_grid_quadratic μ A e (by decide) hm hL hb hp hs htrial herror hgrid
        hdensL hNyquist hlocal hcut k hk hz he' (mode k hk hz he'))
  refine actual_palm_force_propagation μ palm uniform A P (lt_of_lt_of_le zero_lt_one hL)
    hp hpp hdens hM hDom ?_ hLarge
  convert hF using 1
  dsimp [stokesLowerCoeff,K]
  ring

theorem actual_stokes_palm_log_d4
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (palm uniform : Measure Ξ) [IsProbabilityMeasure palm] [IsProbabilityMeasure uniform]
    {m : ℕ} {L b p s κ κmax M Dom : ℝ}
    (A : ActualStokesCore (H:=H) μ 4 m L b p s)
    (P : ActualPalmInputs μ palm uniform A κ κmax M Dom)
    (e : Fin 4 → ℝ) (he : ∑ i, (e i)^2 = 1)
    {trialC errorC gridDensity c : ℝ}
    (hm : 0 < m) (hmL : (m:ℝ) ≤ L) (hL : 1 ≤ L) (hb : 0 < b)
    (hp : 0 < p) (hpp : p < 1) (hs : 0 < s) (hdens : 0 < κmax)
    (hM : 0 ≤ M) (hDom : 0 < Dom)
    (htrial : 0 < trialC) (herror : 0 ≤ errorC) (hgrid : 0 < gridDensity)
    (hdensL : gridDensity*L^4 ≤ (m:ℝ)^4)
    (hNyquist : 2*c*Real.sqrt L < m) (hc : 0 < c) (hcutoff : (36/c)^4 ≤ L)
    (hlocal : errorC*c*Real.sqrt L/L ≤ 3/32)
    (hcut : (A.G/2+A.R/2+A.Cdiag)*c^2 ≤ b*rateC s gridDensity trialC/2)
    (mode : ∀ k : Fin 4 → ℤ, 0 < length k → length k ≤ c*Real.sqrt L →
      |align e k| ≤ (3/4)*length k → FlattenedMode μ A e k trialC errorC)
    (hLarge : 4*M^2 ≤ p^2*(1-p)*(stokesLowerCoeff b p s gridDensity trialC*
      (Real.log L/(12*Real.log 2*36^4)))/κmax) :
    p^2*(1-p)*(stokesLowerCoeff b p s gridDensity trialC*
      (Real.log L/(12*Real.log 2*36^4)))/(4*κmax) ≤ variance P.V palm ∧
    p^2*(1-p)*(stokesLowerCoeff b p s gridDensity trialC*
      (Real.log L/(12*Real.log 2*36^4)))/(4*κmax*Dom) ≤ variance P.V uniform := by
  let K := b*rateC s gridDensity trialC/(2*p^2)
  have hK : 0 ≤ K := by dsimp [K,rateC]; positivity
  have hF := frobenius_growth_4 hm hmL hL hK hNyquist hc hcutoff e he
    A.phase A.D A.diagonal (fun k hk hz he' =>
      actual_stokes_grid_quadratic μ A e (by decide) hm hL hb hp hs htrial herror hgrid
        hdensL hNyquist hlocal hcut k hk hz he' (mode k hk hz he'))
  refine actual_palm_force_propagation μ palm uniform A P (lt_of_lt_of_le zero_lt_one hL)
    hp hpp hdens hM hDom ?_ hLarge
  convert hF using 1
  dsimp [stokesLowerCoeff,K]
  ring
end CaflischStokes
