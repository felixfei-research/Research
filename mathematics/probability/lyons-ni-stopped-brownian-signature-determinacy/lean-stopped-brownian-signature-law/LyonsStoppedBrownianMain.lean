import LyonsStoppedCoefficients
import LyonsRealification
import Mathlib.Analysis.Complex.RealDeriv

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal Topology
noncomputable section
namespace LyonsTransport
variable {d : ℕ}

theorem iteratedDeriv_real_radial (f : ℂ→ℂ) (ha : ∀ z, AnalyticAt ℂ f z)
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ => f (y:ℂ)) x = iteratedDeriv n f (x:ℂ) := by
  have H (n : ℕ) (z : ℂ) : AnalyticAt ℂ (iteratedDeriv n f) z := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using ha z
    | succ n hn => rw [iteratedDeriv_succ]; exact hn.deriv
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    have E : iteratedDeriv n (fun y : ℝ => f (y:ℂ)) =
        fun y : ℝ => iteratedDeriv n f (y:ℂ) := funext ih
    rw [E]
    exact ((H n (x:ℂ)).differentiableAt.hasDerivAt.comp_ofReal).deriv

def realRadialCoeff {k : ℕ} (B : Fin d→Mat k) (a b : Fin (k+1)) (x : ℝ) (n : ℕ)
    (q : SignatureState d) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun y : ℝ => matrixDev B a b q.val (y:ℂ)) x

theorem realRadialCoeff_eq_state {k : ℕ} (B : Fin d→Mat k) (a b : Fin (k+1)) (x : ℝ) (n : ℕ)
    (q : SignatureState d) :
    realRadialCoeff B a b x n q = stateRadialCoeff B a b x n q := by
  unfold realRadialCoeff stateRadialCoeff radialTaylorCoeff
  rw [iteratedDeriv_real_radial _ (fun z =>
    entire_matrixDev B a b q.val ((entireProjective_iff q.val).mp q.property.1) z)]

/-- Input at the stopped signature of a fixed continuous semimartingale:
Liu--Lyu--Ni Theorems 3.26 (35) and 3.27. The first is only a bound on
actual real-center derivatives for tuples with real skew entries. In
particular it makes no analyticity or assumption on a competing law. -/
structure LLNStopMomentInputs {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S : Ω→SignatureState d) (V K : Ω→ℝ) : Prop where
  word : ∀ α γ : ℝ, 0<α → 0<γ → Integrable (fun ω => Real.exp (α*V ω+γ*K ω)) P →
    ∀ w, Integrable (fun ω => (S ω).val w) P
  radial : ∀ α γ : ℝ, 0<α → 0<γ → Integrable (fun ω => Real.exp (α*V ω+γ*K ω)) P →
    ∀ (k : ℕ) (B : Fin d→Mat k), (∀ i a b,(B i a b).im=0) →
      (∀ i,(B i)ᴴ = -B i) →
      ∃ R>0, ∃ M≥0, ∀ a b x n,
        MemLp (fun ω => realRadialCoeff B a b x n (S ω)) 2 P ∧
        eLpNorm (fun ω => realRadialCoeff B a b x n (S ω)) 2 P ≤
          ENNReal.ofReal (M*(R⁻¹)^n)

theorem brownian_bracket_exponential_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (τ V K : Ω→ℝ) (hτ : Measurable τ)
    (hτ0 : ∀ᵐ ω ∂P,0≤τ ω)
    (hV : V =ᵐ[P] fun _=>0) (hK : K =ᵐ[P] fun ω => (d:ℝ)*τ ω)
    (α : ℝ) (hα : 0<α) (hexp : Integrable (fun ω => Real.exp (α*τ ω)) P) :
    ∃ γ>0, Integrable (fun ω => Real.exp (1*V ω+γ*K ω)) P := by
  let γ := α/((d:ℝ)+1)
  have γ0 : 0<γ := by dsimp [γ]; positivity
  have dc : (0:ℝ)≤d := Nat.cast_nonneg _
  have γd : γ*d≤α := by
    dsimp [γ]
    rw [div_mul_eq_mul_div₀,div_le_iff₀ (by positivity : 0<(d:ℝ)+1)]
    nlinarith
  have hM : AEStronglyMeasurable (fun ω => Real.exp ((γ*d)*τ ω)) P :=
    (Real.continuous_exp.measurable.comp (hτ.const_mul _)).aestronglyMeasurable
  refine ⟨γ,γ0,(hexp.mono' hM ?_).congr ?_⟩
  · filter_upwards [hτ0] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right γd hω)
  · filter_upwards [hV,hK] with ω hωV hωK
    change V ω = 0 at hωV
    change K ω = (d:ℝ)*τ ω at hωK
    rw [hωV,hωK,mul_zero,zero_add,mul_assoc]

/-- Stopped Brownian signature determinacy against arbitrary Borel laws on the
entire group-like state space. S is the canonical stopped Stratonovich lift on its
underlying probability space. The separate LLN analytic estimates are instantiated
with the stopped Brownian variation V=0 and bracket K=dτ. -/
theorem actual_stopped_brownian_signature_determined {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Ω→SignatureState d) (hS : Measurable S)
    (τ V K : Ω→ℝ) (hτ : Measurable τ) (hτ0 : ∀ᵐ ω ∂P,0≤τ ω)
    (hV : V =ᵐ[P] fun _=>0) (hK : K =ᵐ[P] fun ω => (d:ℝ)*τ ω)
    (hexp : ∃ α>0, Integrable (fun ω => Real.exp (α*τ ω)) P)
    (lln : LLNStopMomentInputs P S V K)
    (ν : Measure (SignatureState d)) [IsProbabilityMeasure ν]
    (hν : ∀ w, Integrable (fun q : SignatureState d => q.val w) ν)
    (hm : ∀ w, (∫ ω, (S ω).val w ∂P) = ∫ q : SignatureState d, q.val w ∂ν) :
    P.map S = ν := by
  let μ := P.map S
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hS.aemeasurable
  obtain ⟨α,α0,H⟩ := hexp
  obtain ⟨γ,γ0,HE⟩ := brownian_bracket_exponential_moment P τ V K hτ hτ0 hV hK α α0 H
  have hi (w : List (Fin d)) : Integrable (fun q : SignatureState d => q.val w) μ := by
    apply (integrable_map_measure (measurable_state_word w).aestronglyMeasurable hS.aemeasurable).mpr
    exact lln.word 1 γ one_pos γ0 HE w
  have hh (w : List (Fin d)) : (∫ q : SignatureState d, q.val w ∂μ) = ∫ q : SignatureState d, q.val w ∂ν := by
    rw [show μ=P.map S from rfl, integral_map hS.aemeasurable (measurable_state_word w).aestronglyMeasurable]
    exact hm w
  apply published_reference_analytic_law_determination μ ν hi hν hh
  intro k B hB
  let C := fun i=>realGenerator (B i)
  obtain ⟨R,R0,M,M0,hMom⟩ := lln.radial 1 γ one_pos γ0 HE (doubleRank k) C
    (fun i=>realGenerator_real (B i)) (fun i=>realGenerator_skew (B i) (hB i))
  have strip (a b : Fin (doubleRank k+1)) :=
    state_strip_from_pushforward_coefficients P S hS C a b R R0 M M0
      (fun x n => by simpa only [realRadialCoeff_eq_state] using (hMom a b x n).1)
      (fun x n => by simpa only [realRadialCoeff_eq_state] using (hMom a b x n).2)
  choose F Fana Frep using strip
  let D := horizontalStrip (R/2)
  let G (a b : Fin (k+1)) (z : ℂ) : L2 (SignatureState d) μ :=
    F (reIdxL a) (reIdxL b) z + Complex.I • F (reIdxR a) (reIdxL b) z
  have hR2 : 0 < R/2 := by linarith
  refine ⟨D,G,horizontalStrip_open _,horizontalStrip_preconnected _,?_,?_,?_,?_⟩
  · simpa [D,horizontalStrip] using hR2
  · simpa [D,horizontalStrip] using hR2
  · intro a b
    exact (Fana (reIdxL a) (reIdxL b)).add (analyticOnNhd_const.smul (Fana (reIdxR a) (reIdxL b)))
  · intro a b z hz
    filter_upwards [Lp.coeFn_add (F (reIdxL a) (reIdxL b) z) (Complex.I • F (reIdxR a) (reIdxL b) z),
      Lp.coeFn_smul Complex.I (F (reIdxR a) (reIdxL b) z),
      Frep (reIdxL a) (reIdxL b) z hz, Frep (reIdxR a) (reIdxL b) z hz] with q hAdd hS hLeft hRight
    change (F (reIdxL a) (reIdxL b) z + Complex.I • F (reIdxR a) (reIdxL b) z) q = _
    rw [hAdd,Pi.add_apply,hS,Pi.smul_apply,smul_eq_mul,hLeft,hRight]
    exact (matrixDev_real_completion B a b q.val ((entireProjective_iff q.val).mp q.property.1) z).symm

#print axioms actual_stopped_brownian_signature_determined
end LyonsTransport
