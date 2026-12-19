import RobinSmoothIdentifications
import RobinGaugeDerivatives
import RobinThinMain

open MeasureTheory Set Filter Topology
open scoped BigOperators

noncomputable section
namespace RobinSmoothing
open RobinThin

variable {V Hm G K X E F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Hm] [NormedSpace ℝ Hm]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem same_form_first_le_second {k : ℕ} {D ε β : ℝ}
    (A₁ : PhysicalRobinIndexCharts k D ε β 1 V Hm G K X E F)
    (A₂ : PhysicalRobinIndexCharts k D ε β 2 V Hm G K X E F)
    (n : ℕ) (hfields : A₁.fields n = A₂.fields n) :
    (A₁.core.P n).value ≤ (A₂.core.P n).value := by
  let P := A₁.core.P n
  let Q := A₂.core.P n
  have hm u : ‖P.mass u‖^2=‖Q.mass u‖^2 := by
    change ‖(A₁.core.P n).mass u‖^2=‖(A₂.core.P n).mass u‖^2
    rw [A₁.physicalMass,A₂.physicalMass,hfields]
  have he u : ‖P.energy u‖^2=‖Q.energy u‖^2 := by
    change ‖(A₁.core.P n).energy u‖^2=‖(A₂.core.P n).energy u‖^2
    rw [A₁.physicalEnergy,A₂.physicalEnergy,hfields]
  let u := Q.modes 0
  have hu := Q.mode_mass _ (single_coeffs (0 : Fin 2))
  have hue := Q.mode_energy _ (single_coeffs (0 : Fin 2))
  rw [trial_single] at hu hue
  apply P.variational (fun _ => u)
  intro c hc
  have hc0 : (c 0)^2=1 := by simpa [UnitCoefficients,Fin.sum_univ_one] using hc
  have hac : |c 0|^2=1 := by rw [sq_abs,hc0]
  have htrial : trialCombination (fun _ : Fin 1 => u) c = c 0 • u := by
    simp [trialCombination,Fin.sum_univ_one]
  rw [hm,he,htrial]
  simp only [map_smul,norm_smul,Real.norm_eq_abs,mul_pow,hac,one_mul]
  have hP : 0<‖P.mass u‖ := by
    have hh := hm u
    change ‖Q.mass u‖=1 at hu
    rw [hu,one_pow] at hh
    by_contra! hnp
    have : ‖P.mass u‖=0 := le_antisymm hnp (norm_nonneg _)
    rw [this] at hh
    norm_num at hh
  have hcabs : 0 < |c 0| := by
    by_contra! hn
    have : |c 0|=0 := le_antisymm hn (abs_nonneg _)
    rw [this] at hac
    norm_num at hac
  refine ⟨mul_pos hcabs hP,?_⟩
  change ‖Q.energy u‖^2≤Q.value*‖Q.mass u‖^2
  change ‖Q.mass u‖=1 at hu
  rw [hu,one_pow,mul_one]
  exact hue

/-- Real normalized Robin form data for the two lowest fixed indices,
with a common set of physical trial, gradient, and trace readouts. -/
structure SmoothPhysicalTwoIndices (k : ℕ) (D ε β : ℝ) (Λ₁ Λ₂ : ℝ)
    (V Hm G K X E F : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Hm] [NormedSpace ℝ Hm]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  first : PhysicalRobinIndexCharts k D ε β 1 V Hm G K X E F
  second : PhysicalRobinIndexCharts k D ε β 2 V Hm G K X E F
  fieldsAgree : ∀ n, first.fields n=second.fields n
  firstLimit : first.core.P₀.value=Λ₁
  secondLimit : second.core.P₀.value=Λ₂

theorem actual_normalized_smooth_gap_tendsto {k : ℕ} {D ε β l₁ l₂ : ℝ}
    (A : SmoothPhysicalTwoIndices k D ε β l₁ l₂ V Hm G K X E F) :
    Tendsto (fun n => (A.second.core.P n).value-(A.first.core.P n).value)
      atTop (𝓝 (l₂-l₁)) := by
  simpa only [A.firstLimit,A.secondLimit] using
    (actual_smooth_robin_index_converges A.second).sub (actual_smooth_robin_index_converges A.first)

theorem smooth_strict_convex_fixed_diameter_exponential_branch
    (k : ℕ) {D β C : ℝ} (hD : 0<D) (hβ : 0<β) (hC : 0≤C)
    (E₁ E₂ Λ₁ Λ₂ : ℝ→ℝ)
    (hThinForms : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ σ ψ traceψ gx gy,
      ThinRobinFormInputs k D β C ε ((D/thinRawDiameter k D ε)*β)
        (E₁ ε) (E₂ ε) σ ψ traceψ gx gy)
    (hDilation : ∀ᶠ ε : ℝ in 𝓝[>] 0, Λ₂ ε-Λ₁ ε =
      (D/thinRawDiameter k D ε)^(-2:ℤ) * (E₂ ε-E₁ ε))
    (hCharts : ∀ᶠ ε : ℝ in 𝓝[>] 0, Nonempty
      (SmoothPhysicalTwoIndices k D ε β (Λ₁ ε) (Λ₂ ε) V Hm G K X E F)) :
    ∃ A c : ℝ, 0<A ∧ 0<c ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ S : SmoothPhysicalTwoIndices k D ε β (Λ₁ ε) (Λ₂ ε) V Hm G K X E F,
        ∃ n, sSup (domainDistances (normalizedSmoothDomain k D ε n)) = D ∧
          normalizedSmoothDomain k D ε n = {x | normalizedExpDefining k D ε n x<1} ∧
          ContDiff ℝ ⊤ (normalizedExpDefining k D ε n) ∧
          StrictConvex ℝ {x | normalizedExpDefining k D ε n x≤1} ∧
          (∀ x, normalizedExpDefining k D ε n x=1 →
            0 < deriv (fun t : ℝ => normalizedExpDefining k D ε n (t • x)) 1) ∧
          0≤(S.second.core.P n).value-(S.first.core.P n).value ∧
          (S.second.core.P n).value-(S.first.core.P n).value ≤ A*Real.exp (-c/Real.sqrt ε) := by
  obtain ⟨A,c,hA,hc,hThin⟩ :=
    fixed_diameter_thin_robin_exponential_collapse k hD hβ hC E₁ E₂ Λ₁ Λ₂ hThinForms hDilation
  refine ⟨2*A,c,by positivity,hc,?_⟩
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε∈Ioi (0:ℝ) := self_mem_nhdsWithin
  filter_upwards [hThin,hCharts,hpos] with ε hThinE hAE he
  obtain ⟨S⟩ := hAE
  have he' : 0<ε := he
  let scale := Real.exp (-c/Real.sqrt ε)
  have hscale : 0<scale := Real.exp_pos _
  have hgap := hThinE.2.2
  have hsum : Λ₂ ε-Λ₁ ε < 2*A*scale := by
    change Λ₂ ε-Λ₁ ε ≤ A*scale at hgap
    linarith [mul_pos hA hscale]
  have hLimit := actual_normalized_smooth_gap_tendsto S
  obtain ⟨n,hn⟩ := (hLimit.eventually_lt_const hsum).exists
  obtain ⟨heq,hsmooth,hstrict,hregular⟩ := normalized_smooth_regular_definition k hD he' n
  exact ⟨S,n,normalized_smooth_diameter_exact k hD he' n,heq,hsmooth,hstrict,hregular,
    sub_nonneg.mpr (same_form_first_le_second S.first S.second n (S.fieldsAgree n)),hn.le⟩

#print axioms smooth_strict_convex_fixed_diameter_exponential_branch

theorem smooth_strict_convex_fixed_diameter_gap_arbitrarily_small
    (k : ℕ) {D β C : ℝ} (hD : 0<D) (hβ : 0<β) (hC : 0≤C)
    (E₁ E₂ Λ₁ Λ₂ : ℝ→ℝ)
    (hThinForms : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ σ ψ traceψ gx gy,
      ThinRobinFormInputs k D β C ε ((D/thinRawDiameter k D ε)*β)
        (E₁ ε) (E₂ ε) σ ψ traceψ gx gy)
    (hDilation : ∀ᶠ ε : ℝ in 𝓝[>] 0, Λ₂ ε-Λ₁ ε =
      (D/thinRawDiameter k D ε)^(-2:ℤ) * (E₂ ε-E₁ ε))
    (hCharts : ∀ᶠ ε : ℝ in 𝓝[>] 0, Nonempty
      (SmoothPhysicalTwoIndices k D ε β (Λ₁ ε) (Λ₂ ε) V Hm G K X E F))
    (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ S : SmoothPhysicalTwoIndices k D ε β (Λ₁ ε) (Λ₂ ε) V Hm G K X E F,
      ∃ n, sSup (domainDistances (normalizedSmoothDomain k D ε n)) = D ∧
        normalizedSmoothDomain k D ε n = {x | normalizedExpDefining k D ε n x<1} ∧
        ContDiff ℝ ⊤ (normalizedExpDefining k D ε n) ∧
        StrictConvex ℝ {x | normalizedExpDefining k D ε n x≤1} ∧
        (∀ x, normalizedExpDefining k D ε n x=1 →
          0 < deriv (fun t : ℝ => normalizedExpDefining k D ε n (t • x)) 1) ∧
        0≤(S.second.core.P n).value-(S.first.core.P n).value ∧
        (S.second.core.P n).value-(S.first.core.P n).value < δ := by
  obtain ⟨A,c,hA,hc,hrate⟩ :=
    smooth_strict_convex_fixed_diameter_exponential_branch
      k hD hβ hC E₁ E₂ Λ₁ Λ₂ hThinForms hDilation hCharts
  have hdecay := (tendsto_const_nhds (x:=A)).mul (exp_thickness_tendsto_zero hc)
  rw [mul_zero] at hdecay
  filter_upwards [hrate,hdecay.eventually_lt_const hδ] with ε he hs
  obtain ⟨S,n,hdiam,heq,hcd,hstrict,hreg,hord,hsmall⟩ := he
  exact ⟨S,n,hdiam,heq,hcd,hstrict,hreg,hord,hsmall.trans_lt hs⟩

#print axioms smooth_strict_convex_fixed_diameter_gap_arbitrarily_small
end RobinSmoothing
