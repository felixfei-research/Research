import NativeFockR76
import NeutralFrohlichActualShortFieldCosts

/-! Actual finite Fock commutator pairing and residual Young estimates.
The electronic derivative may be inserted as p, no abstract Hilbert
B-field or CCR premise remains; the electronic integration-by-parts
identity itself is not asserted here. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

theorem finiteFockEnergy_nonneg (K : ℕ) (ψ : ∀ n, Sector n → E) :
    0 ≤ finiteFockEnergy K ψ := by
  unfold finiteFockEnergy sectorEnergy
  exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem shiftedNumberActual_nonneg (K : ℕ) (L : PhysSpace → ℝ) (ψ : ∀ n, Sector n → E) :
    0 ≤ shiftedNumberActual K L ψ := by
  unfold shiftedNumberActual columnEnergy smearEnergy sectorEnergy
  exact add_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))

theorem actual_field_restricted_energy_le (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ)
    (ψ : ∀ n, Sector n → E) :
    finiteFockEnergy K (shiftedFieldAction K f c ψ) ≤ fieldEnergyActual K f c ψ := by
  unfold finiteFockEnergy fieldEnergyActual
  change (∑ n ∈ Finset.range (K+1), sectorEnergy (shiftedFieldAction K f c ψ n)) ≤
    ∑ n ∈ Finset.range (K+1+1), sectorEnergy (shiftedFieldAction K f c ψ n)
  rw [Finset.sum_range_succ _ (K+1)]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

def physical_pairing (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ)
    (p ψ : ∀ n, Sector n → E) : ℝ :=
  ∑ n ∈ Finset.range (K+1), pairEnergy (p n) (shiftedFieldAction K f c ψ n)

theorem physical_pairing_Young (K : ℕ) (f : PhysSpace → ℝ) (c lam : ℝ)
    (p ψ : ∀ n, Sector n → E) (hf : MemLp f 2 volume)
    (hp : ∀ n ≤ K, MemLp (p n) 2 (ν n)) (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n))
    (hlam : 0 ≤ lam) :
    2*lam*|physical_pairing K f c p ψ| ≤
      finiteFockEnergy K p/4 + 4*lam^2*fieldEnergyActual K f c ψ := by
  have hB (n : ℕ) : MemLp (shiftedFieldAction K f c ψ n) 2 (ν n) :=
    (action_annihilator_memLp K f c ψ hf hψ n).add (action_creator_memLp K f c ψ hf hψ n)
  have hpair := finite_pair_abs_le K p (shiftedFieldAction K f c ψ) hp (fun n _ => hB n)
  have hE := actual_field_restricted_energy_le K f c ψ
  have hA0 := finiteFockEnergy_nonneg K p
  have hB0 := (finiteFockEnergy_nonneg K _).trans hE
  calc
    _ ≤ 2*lam*(Real.sqrt (finiteFockEnergy K p) * Real.sqrt (finiteFockEnergy K (shiftedFieldAction K f c ψ))) :=
      mul_le_mul_of_nonneg_left hpair (by positivity)
    _ ≤ 2*lam*(Real.sqrt (finiteFockEnergy K p) * Real.sqrt (fieldEnergyActual K f c ψ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) (by positivity)) (by positivity)
    _ ≤ _ := by
      have ht := sq_nonneg (Real.sqrt (finiteFockEnergy K p)/2 - 2*lam*Real.sqrt (fieldEnergyActual K f c ψ))
      have h1 := Real.sq_sqrt hA0
      have h2 := Real.sq_sqrt hB0
      calc
        _ ≤ (Real.sqrt (finiteFockEnergy K p))^2/4 +
          4*lam^2*(Real.sqrt (fieldEnergyActual K f c ψ))^2 := by nlinarith only [ht]
        _ = _ := by rw [h1,h2]

def physicalLocalKinetic (K : ℕ) (p : ι → Fin 3 → (n : ℕ) → Sector n → E) : ℝ :=
  ∑ i, ∑ l, finiteFockEnergy K (p i l)

theorem actual_scaled_physical_commutator_Young (K : ℕ) (x : ι → PhysSpace) (hx : Function.Injective x)
    (c0 α : ℝ) (hc0 : 0 < c0) (hα : 0 < α)
    (h : Fin 3 → PhysSpace → ℝ) (L : PhysSpace → ℝ) (ψ : ∀ n, Sector n → E)
    (p : ι → Fin 3 → (n : ℕ) → Sector n → E)
    (hhs : ∀ l y, 1 ≤ ‖y‖ → h l y=0)
    (hhm : ∀ l, Measurable (h l)) (hhI : ∀ l, Integrable (fun y => ‖h l y‖^2) volume)
    (hL : MemLp L 2 volume) (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n)) (hB : ∀ n ≤ K, Bosonic (ψ n))
    (hp : ∀ i l n, n ≤ K → MemLp (p i l n) 2 (ν n)) :
    (∑ i, ∑ l, 2*Real.sqrt α*|physical_pairing K (shortHFrame x c0 α h i l)
      (scalarOverlap (shortHFrame x c0 α h i l) L) (p i l) ψ|) ≤
      physicalLocalKinetic K p/4 +
      16*α*(globalRadius c0 α*shortHUnitTrace h)*shiftedNumberActual K L ψ +
      8*α*(globalRadius c0 α*shortHUnitTrace h)*(Fintype.card ι : ℝ)*finiteFockEnergy K ψ := by
  have hh (i : ι) (l : Fin 3) : MemLp (shortHFrame x c0 α h i l) 2 volume := by
    have hm : Measurable (shortHFrame x c0 α h i l) := by
      unfold shortHFrame scaledShortProfile
      dsimp only
      exact ((hhm l).comp (by fun_prop)).const_mul _
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
      (actual_scaled_profile_sq_integrable _ _ (actual_short_frame_radius_pos x hx c0 α hc0 hα i)
      _ (hhI l) _)
  have hGram := actual_scaled_short_Fock_B_gram K x hx c0 α hc0 hα h L ψ hhs hhm hhI hL hψ hB
  have hy := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun i _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun l _ =>
      physical_pairing_Young K (shortHFrame x c0 α h i l) (scalarOverlap (shortHFrame x c0 α h i l) L) (Real.sqrt α) (p i l) ψ (hh i l) (hp i l) hψ (Real.sqrt_nonneg α)
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Real.sq_sqrt hα.le] at hy
  unfold physicalLocalKinetic
  have hG := mul_le_mul_of_nonneg_left hGram (show 0 ≤ 4*α by positivity)
  simp only [← Finset.mul_sum]
  linarith only [hy,hG]

theorem actual_scaled_physical_residual_Young (K : ℕ) (x : ι → PhysSpace) (hx : Function.Injective x)
    (c0 α : ℝ) (hc0 : 0 < c0) (hα : 0 < α)
    (a : ι → Fin 3 → ℝ) (D : Fin 3 → PhysSpace → ℝ) (L : PhysSpace → ℝ)
    (ψ : ∀ n, Sector n → E)
    (hDs : ∀ l y, 1 ≤ ‖y‖ → D l y=0) (hDm : ∀ l, Measurable (D l))
    (hDI : ∀ l, Integrable (fun y => ‖D l y‖^2) volume) (ha : ∀ i, (∑ l, (a i l)^2)≤1/16)
    (hL : MemLp L 2 volume) (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n)) (hB : ∀ n ≤ K, Bosonic (ψ n)) :
    Real.sqrt α * |physical_field_pair K (fun y => ∑ i, shortRFrame x c0 α a D i y)
      (scalarOverlap (fun y => ∑ i, shortRFrame x c0 α a D i y) L) ψ| ≤
      shiftedNumberActual K L ψ/4 +
        4*α*shortRUnitTrace D*frameRadiusCost x c0 α*finiteFockEnergy K ψ := by
  let W := shortRUnitTrace D * frameRadiusCost x c0 α
  let P := finiteFockEnergy K ψ
  let G := shiftedNumberActual K L ψ
  have hW : 0 ≤ W := mul_nonneg (shortRUnitTrace_nonneg D)
    (Finset.sum_nonneg fun i _ => inv_nonneg.mpr (actual_short_frame_radius_pos x hx c0 α hc0 hα i).le)
  have hP : 0 ≤ P := finiteFockEnergy_nonneg K ψ
  have hG : 0 ≤ G := shiftedNumberActual_nonneg K L ψ
  have H := actual_scaled_short_Fock_residual K x hx c0 α hc0 hα a D L ψ hDs hDm hDI ha hL hψ hB
  calc
    _ ≤ Real.sqrt α*(2*Real.sqrt P*Real.sqrt (W*G)) := mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg α)
    _ = 2*Real.sqrt α*Real.sqrt P*Real.sqrt W*Real.sqrt G := by rw [Real.sqrt_mul hW]; ring
    _ ≤ (Real.sqrt G)^2/4 + 4*(Real.sqrt α)^2*(Real.sqrt P)^2*(Real.sqrt W)^2 := by
      nlinarith only [sq_nonneg (Real.sqrt G/2 - 2*Real.sqrt α*Real.sqrt P*Real.sqrt W)]
    _ = _ := by rw [Real.sq_sqrt hG, Real.sq_sqrt hα.le, Real.sq_sqrt hP, Real.sq_sqrt hW]; unfold W P G; ring

end NeutralFrohlichFock
