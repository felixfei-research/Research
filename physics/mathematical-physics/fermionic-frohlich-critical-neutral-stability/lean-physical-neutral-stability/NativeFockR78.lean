import NativeFockR77

/-! Physical finite-Fock local shifted-form coercivity before the
electronic integration-by-parts identity and conditional spin-LT step.
All short-field terms now use actual sector-pair integrals. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

def physicalCommTerm (K : ℕ) (x : ι → PhysSpace) (c0 α : ℝ)
    (h : Fin 3 → PhysSpace → ℝ) (L : PhysSpace → ℝ) (ψ : ∀ n, Sector n → E)
    (p : ι → Fin 3 → (n : ℕ) → Sector n → E) : ℝ :=
  ∑ i, ∑ l, 2*Real.sqrt α*physical_pairing K (shortHFrame x c0 α h i l)
      (scalarOverlap (shortHFrame x c0 α h i l) L) (p i l) ψ

def physicalResTerm (K : ℕ) (x : ι → PhysSpace) (c0 α : ℝ)
    (a : ι → Fin 3 → ℝ) (D : Fin 3 → PhysSpace → ℝ) (L : PhysSpace → ℝ)
    (ψ : ∀ n, Sector n → E) : ℝ :=
  Real.sqrt α * physical_field_pair K (fun y => ∑ i, shortRFrame x c0 α a D i y)
    (scalarOverlap (fun y => ∑ i, shortRFrame x c0 α a D i y) L) ψ

def localShiftedFormPhysical (K : ℕ) (x : ι → PhysSpace) (c0 α : ℝ)
    (h : Fin 3 → PhysSpace → ℝ) (a : ι → Fin 3 → ℝ) (D : Fin 3 → PhysSpace → ℝ)
    (L : PhysSpace → ℝ) (ψ : ∀ n, Sector n → E)
    (p : ι → Fin 3 → (n : ℕ) → Sector n → E) (scalar : ℝ) : ℝ :=
  physicalLocalKinetic K p + shiftedNumberActual K L ψ -
    physicalCommTerm K x c0 α h L ψ p + physicalResTerm K x c0 α a D L ψ + scalar

/-- Local shifted form coercivity without an assumed CCR, shifted-number
square identity, or field norm estimate. The remaining scalar bound
and actual identification of this form with the Hamiltonian after
electronic integration by parts are stated as separate obligations. -/
theorem physical_local_shifted_form_coercivity (K : ℕ) (x : ι → PhysSpace) (hx : Function.Injective x)
    (c0 α Cs C : ℝ) (hc0 : 0 < c0) (hα : 0 < α) (hCs : 0 ≤ Cs)
    (h : Fin 3 → PhysSpace → ℝ) (a : ι → Fin 3 → ℝ) (D : Fin 3 → PhysSpace → ℝ)
    (L : PhysSpace → ℝ) (ψ : ∀ n, Sector n → E) (p : ι → Fin 3 → (n : ℕ) → Sector n → E)
    (hhs : ∀ l y, 1 ≤ ‖y‖ → h l y=0)
    (hhm : ∀ l, Measurable (h l)) (hhI : ∀ l, Integrable (fun y => ‖h l y‖^2) volume)
    (hDs : ∀ l y, 1 ≤ ‖y‖ → D l y=0) (hDm : ∀ l, Measurable (D l))
    (hDI : ∀ l, Integrable (fun y => ‖D l y‖^2) volume) (ha : ∀ i, (∑ l, (a i l)^2)≤1/16)
    (hL : MemLp L 2 volume) (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n)) (hB : ∀ n ≤ K, Bosonic (ψ n))
    (hp : ∀ i l n, n ≤ K → MemLp (p i l n) 2 (ν n))
    (hC1 : 16*shortHUnitTrace h ≤ C) (hC2 : 4*shortRUnitTrace D + Cs ≤ C)
    (hcap : C*α*globalRadius c0 α ≤ 1/4)
    (scalar : ℝ)
    (hScalar : |scalar| ≤ Cs*α*frameRadiusCost x c0 α*finiteFockEnergy K ψ) :
    3/4*physicalLocalKinetic K p + 1/2*shiftedNumberActual K L ψ -
      C*α*frameRadiusCost x c0 α*finiteFockEnergy K ψ -
      C*α*globalRadius c0 α*(Fintype.card ι : ℝ)*finiteFockEnergy K ψ ≤
      localShiftedFormPhysical K x c0 α h a D L ψ p scalar := by
  let T := physicalLocalKinetic K p
  let G := shiftedNumberActual K L ψ
  let P := finiteFockEnergy K ψ
  let R := globalRadius c0 α
  let Q := frameRadiusCost x c0 α
  let N := (Fintype.card ι : ℝ)
  let Ch := shortHUnitTrace h
  let Cr := shortRUnitTrace D
  have hP : 0 ≤ P := finiteFockEnergy_nonneg K ψ
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ =>
    inv_nonneg.mpr (actual_short_frame_radius_pos x hx c0 α hc0 hα i).le
  have hR : 0 ≤ R := (globalRadius_pos hc0 hα).le
  have hN : 0 ≤ N := by unfold N; positivity
  have hG : 0 ≤ G := shiftedNumberActual_nonneg K L ψ
  have hc := actual_scaled_physical_commutator_Young K x hx c0 α hc0 hα h L ψ p hhs hhm hhI hL hψ hB hp
  have hr := actual_scaled_physical_residual_Young K x hx c0 α hc0 hα a D L ψ hDs hDm hDI ha hL hψ hB
  have hComm : |physicalCommTerm K x c0 α h L ψ p| ≤ T/4+16*α*Ch*R*G+8*α*Ch*R*(N*P) := by
    have htri : |physicalCommTerm K x c0 α h L ψ p| ≤
      ∑ i, ∑ l, 2*Real.sqrt α*|physical_pairing K (shortHFrame x c0 α h i l)
        (scalarOverlap (shortHFrame x c0 α h i l) L) (p i l) ψ| := by
      unfold physicalCommTerm
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 2*Real.sqrt α by positivity)]
    refine htri.trans ?_
    change _ ≤ T/4+16*α*Ch*R*G+8*α*Ch*R*(N*P)
    change _ ≤ T/4+16*α*(R*Ch)*G+8*α*(R*Ch)*N*P at hc
    convert hc using 1 <;> ring
  have hRes : |physicalResTerm K x c0 α a D L ψ| ≤ G/4+4*α*Cr*(Q*P) := by
    unfold physicalResTerm
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg α)]
    change _ ≤ G/4+4*α*Cr*Q*P at hr
    convert hr using 1 <;> ring
  have hScalar' : |scalar| ≤ Cs*α*(Q*P) := by
    change |scalar| ≤ Cs*α*Q*P at hScalar
    convert hScalar using 1 <;> ring
  have H := neutral_shifted_bound_assembly α R T G (N*P) (Q*P)
    (localShiftedFormPhysical K x c0 α h a D L ψ p scalar)
    (physicalCommTerm K x c0 α h L ψ p) (physicalResTerm K x c0 α a D L ψ) scalar
    Ch Cr Cs C hα.le hR (mul_nonneg hN hP) hG (mul_nonneg hQ hP)
    (shortHUnitTrace_nonneg h) (shortRUnitTrace_nonneg D) hCs hC1 hC2 hcap hComm hRes hScalar' rfl
  change 3/4*T+1/2*G-C*α*Q*P-C*α*R*N*P ≤ _
  convert H using 1 <;> ring

end NeutralFrohlichFock
