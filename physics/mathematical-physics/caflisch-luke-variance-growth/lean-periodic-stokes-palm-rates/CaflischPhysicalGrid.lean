import CaflischTrial
import CaflischBitProjection
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace
namespace CaflischStokes
variable {H Ω Ξ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] [MeasurableSpace Ξ]
abbrev Grid (d m : ℕ) := Fin d → Fin m

structure ActualStokesCore (μ : Measure Ω) (d m : ℕ) (L b p s : ℝ) where
  S : Ω → Grid d m → Bool
  g : Ω → Grid d m → H
  r : Ω → Grid d m → H
  D : Grid d m → Grid d m → ℝ
  phase : (Fin d → ℤ) → ℝ
  diagonal : ∀ i, D i i = 0
  influence_integrable : ∀ i j, Integrable (fun x => correctedInfluence b (S x) (g x) (r x) i j) μ
  paired_bernoulli_law : ∀ i j,
    (∫ x, correctedInfluence b (S x) (g x) (r x) i j ∂μ) = p^2*D i j
  occupied_integrable : ∀ i, Integrable (fun x => occupied (S x) i) μ
  occupied_mean : ∀ i, (∫ x, occupied (S x) i ∂μ) = s
  G : ℝ
  R : ℝ
  Cdiag : ℝ
  Gpos : 0 ≤ G
  Rpos : 0 ≤ R
  Cdiagpos : 0 ≤ Cdiag
  stable_response : ∀ f : Grid d m → ℝ, (∀ i, |f i| ≤ 1) →
    Integrable (fun x => ‖response f (S x) (g x)‖^2) μ ∧
    (∫ x, ‖response f (S x) (g x)‖^2 ∂μ) ≤ G*L^(d+2)
  disjoint_correction : ∀ f : Grid d m → ℝ, (∀ i, |f i| ≤ 1) →
    Integrable (fun x => ‖response f (S x) (r x)‖^2) μ ∧
    (∫ x, ‖response f (S x) (r x)‖^2 ∂μ) ≤ R*L^d
  diagonal_correction : ∀ f : Grid d m → ℝ, (∀ i, |f i| ≤ 1) →
    Integrable (fun x => diagCost b f (S x) (g x) (r x)) μ ∧
    (∫ x, diagCost b f (S x) (g x) (r x) ∂μ) ≤ Cdiag*L^d

structure FlattenedMode (μ : Measure Ω) {d m : ℕ} {L b p s : ℝ}
    (A : ActualStokesCore (H:=H) μ d m L b p s) (e : Fin d → ℝ)
    (k : Fin d → ℤ) (trialC errorC : ℝ) where
  v : Ω → H
  energy : ∀ᵐ x ∂μ, ‖v x‖^2 ≤ trialC*L^(d-2)*(length k)^2
  meas_force : Integrable (fun x => ⟪response (sineProbe (A.phase k) k) (A.S x) (A.g x),v x⟫_ℝ) μ
  meas_force_sq : Integrable
    (fun x => (⟪response (sineProbe (A.phase k) k) (A.S x) (A.g x),v x⟫_ℝ)^2) μ
  local_readout : ∀ᵐ x ∂μ, ∀ i, A.S x i →
    |⟪A.g x i,v x⟫_ℝ-(1-(align e k/length k)^2)*sineProbe (A.phase k) k i| ≤
       errorC*length k/L

noncomputable def rateC (s gridDensity trialC : ℝ) : ℝ := (s*gridDensity/8)^2/trialC

theorem actual_stokes_grid_quadratic
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d m : ℕ} {L b p s : ℝ}
    (A : ActualStokesCore (H:=H) μ d m L b p s) (e : Fin d → ℝ)
    {trialC errorC gridDensity c : ℝ}
    (hd : 2 ≤ d) (hm : 0 < m) (hL : 1 ≤ L) (hb : 0 < b) (hp : 0 < p) (hs : 0 < s)
    (htrial : 0 < trialC) (herror : 0 ≤ errorC) (hdens : 0 < gridDensity)
    (hdensL : gridDensity*L^d ≤ (m:ℝ)^d)
    (hNyquist : 2*c*Real.sqrt L < m)
    (hlocal : errorC*c*Real.sqrt L/L ≤ 3/32)
    (hcut : (A.G/2+A.R/2+A.Cdiag)*c^2 ≤ b*rateC s gridDensity trialC/2)
    (k : Fin d → ℤ) (hk : 0 < length k) (hband : length k ≤ c*Real.sqrt L)
    (hcone : |align e k| ≤ (3/4)*length k)
    (M : FlattenedMode μ A e k trialC errorC) :
    (b*rateC s gridDensity trialC/(2*p^2))*L^(d+2)/(length k)^2 ≤
      quadratic A.D (sineProbe (A.phase k) k) := by
  let z := length k
  let f : Grid d m → ℝ := sineProbe (A.phase k) k
  let u (x) := response f (A.S x) (A.g x)
  let E := ∫ x, ‖u x‖^2 ∂μ
  let C := A.G/2+A.R/2+A.Cdiag
  let K := rateC s gridDensity trialC
  have hL₀ : 0 < L := by linarith
  have hz : 0 < z := hk
  have hC : 0 ≤ C := by dsimp [C]; linarith [A.Gpos,A.Rpos,A.Cdiagpos]
  have fB (i : Grid d m) : |f i| ≤ 1 := Real.abs_sin_le_one _
  obtain ⟨hU,hUb⟩ := A.stable_response f fB
  obtain ⟨hR,hRb⟩ := A.disjoint_correction f fB
  obtain ⟨hD,hDb⟩ := A.diagonal_correction f fB
  have hnorm : ∑ i, (f i)^2 = (m:ℝ)^d/2 := by
    apply normsq_no_alias hm
    · linarith
    · by_contra! h
      have heq : length k = 0 := by simp [length,sqNorm,h]
      exact hk.ne' heq
  have hP := conic_projection_lower e hk hcone
  have hδ : errorC*z/L ≤ 3/32 := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hband herror) hL₀.le).trans (by simpa [mul_assoc] using hlocal)
  have hF := local_trial_forcing μ f A.S A.g M.v hs.le fB A.occupied_integrable A.occupied_mean
    M.meas_force M.local_readout
  have hFreal : (s*gridDensity/8)*L^d ≤ ∫ x, ⟪u x,M.v x⟫_ℝ ∂μ := by
    apply le_trans _ hF
    rw [hnorm]
    have hcd : (Fintype.card (Grid d m):ℝ) = (m:ℝ)^d := by
      simp [Grid,Fintype.card_fun]
    rw [hcd]
    have hfac : (1/8:ℝ) ≤ (1-(align e k/z)^2)/2 - errorC*z/L := by linarith
    calc
      _ ≤ (s/8)*(m:ℝ)^d := by
        have h := mul_le_mul_of_nonneg_left hdensL (show 0 ≤ s/8 by positivity)
        nlinarith only [h]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hfac (show 0 ≤ s*(m:ℝ)^d by positivity)
        nlinarith only [hh]
  have hEB : K*L^(d+2)/z^2 ≤ E :=
    scale_trial_energy μ u M.v hd hL₀ hz (by positivity) htrial hU M.meas_force M.meas_force_sq
      M.energy hFreal
  have hI := reciprocal_influence_lower μ b p f A.S A.g A.r A.D hL₀
    A.influence_integrable A.paired_bernoulli_law hU hR hD hUb hRb hDb
  have hsimp : A.G*L^(d+2)/(2*L)+L*(A.R*L^d)/2+A.Cdiag*L^d ≤ C*L^(d+1) := by
    have hh : A.G*L^(d+2)/(2*L) = (A.G/2)*L^(d+1) := by
      rw [show d+2=(d+1)+1 by omega,pow_succ]
      field_simp [hL₀.ne']
    have hh₂ := mul_le_mul_of_nonneg_left hL (mul_nonneg A.Cdiagpos (pow_nonneg hL₀.le d))
    rw [hh,pow_succ]
    dsimp [C]
    nlinarith only [hh₂]
  have hc : 0 ≤ c := by
    have hl : 0 < Real.sqrt L := Real.sqrt_pos.2 hL₀
    nlinarith [hband]
  have hZ : z^2 ≤ c^2*L := by
    have h := pow_le_pow_left₀ hz.le hband 2
    rw [mul_pow,Real.sq_sqrt hL₀.le] at h
    exact h
  have hK : 0 ≤ K := div_nonneg (sq_nonneg _) htrial.le
  have herr : C*L^(d+1) ≤ (b*K/2)*L^(d+2)/z^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hz)).2
    have h := mul_le_mul_of_nonneg_left hZ (show 0 ≤ C*L^(d+1) by positivity)
    have h' := mul_le_mul_of_nonneg_right hcut (show 0 ≤ L^(d+2) by positivity)
    rw [show L^(d+2) = L^(d+1)*L from pow_succ _ _] at *
    dsimp [C,K] at *
    nlinarith only [h,h']
  have hEq : (b*K/(2*p^2))*L^(d+2)/z^2*p^2 = (b*K/2)*L^(d+2)/z^2 := by
    field_simp [hp.ne',hz.ne']
  refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hp)
  rw [hEq]
  have hlow := mul_le_mul_of_nonneg_left hEB hb.le
  change b*E-A.G*L^(d+2)/(2*L)-L*(A.R*L^d)/2-A.Cdiag*L^d ≤ p^2*quadratic A.D f at hI
  have htwice : b*(K*L^(d+2)/z^2) = 2*((b*K/2)*L^(d+2)/z^2) := by ring
  rw [htwice] at hlow
  change (b*K/2)*L^(d+2)/z^2 ≤ quadratic A.D f*p^2
  rw [mul_comm (quadratic A.D f) (p^2)]
  linarith only [hlow,hI,hsimp,herr]
end CaflischStokes
