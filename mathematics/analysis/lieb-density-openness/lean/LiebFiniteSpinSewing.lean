import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace LiebFiniteSpinSewing

set_option maxHeartbeats 1200000

abbrev Position (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Config (d N : ℕ) := Fin N → Position d
abbrev Spin (q N : ℕ) := Fin N → Fin q

variable {d n q : ℕ} {K : Type*}
variable [NormedAddCommGroup K] [NormedSpace ℝ K]

def center {N : ℕ} (X : Config d N) : Position d :=
  ((N : ℝ)⁻¹) • ∑ j, X j

def radius {N : ℕ} (X : Config d N) : ℝ :=
  Real.sqrt (∑ j, ‖X j - center X‖ ^ 2)

theorem center_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (X : Config d N) :
    center (X ∘ σ) = center X := by
  unfold center
  change ((N : ℝ)⁻¹) • (∑ j, X (σ j)) = ((N : ℝ)⁻¹) • ∑ j, X j
  rw [Equiv.sum_comp σ X]

theorem radius_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (X : Config d N) :
    radius (X ∘ σ) = radius X := by
  unfold radius
  rw [center_perm σ X]
  exact congrArg Real.sqrt (Equiv.sum_comp σ (fun j => ‖X j - center X‖ ^ 2))

def allSame {N : ℕ} (s0 : Fin q) : Spin q N := fun _ => s0

theorem allSame_perm_iff {N : ℕ} (σ : Equiv.Perm (Fin N))
    (i : Spin q N) (s0 : Fin q) :
    i ∘ σ = allSame s0 ↔ i = allSame s0 := by
  constructor
  · intro h
    funext j
    have e := congrFun h (σ.symm j)
    simpa [Function.comp_def, allSame] using e
  · rintro rfl
    rfl

def spinMass {N : ℕ} (v : Spin q N → K) : ℝ := ∑ s, ‖v s‖ ^ 2

omit [NormedSpace ℝ K] in
theorem spinMass_is_hilbert_sq {N : ℕ} (v : PiLp 2 (fun _ : Spin q N => K)) :
    spinMass (fun s => v s) = ‖v‖ ^ 2 := by
  exact (PiLp.norm_sq_eq_of_L2 (fun _ : Spin q N => K) v).symm

theorem real_smul_mass (t : ℝ) (v : K) : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

def sn {N : ℕ} (γ : ℝ → ℝ) (ell : ℝ) (X : Config d N) : ℝ :=
  Real.sin (γ (radius X / ell))

def cs {N : ℕ} (γ : ℝ → ℝ) (ell : ℝ) (X : Config d N) : ℝ :=
  Real.cos (γ (radius X / ell))

def clipped {N : ℕ} (s0 : Fin q) (γ : ℝ → ℝ) (ell : ℝ)
    (V : Config d N → Spin q N → K) (X : Config d N) (s : Spin q N) : K :=
  if s = allSame s0 then sn γ ell X • V X s else V X s

def removed {N : ℕ} (s0 : Fin q) (γ : ℝ → ℝ) (ell : ℝ)
    (V : Config d N → Spin q N → K) (X : Config d N) (s : Spin q N) : K :=
  if s = allSame s0 then cs γ ell X • V X s else 0

def filler {N : ℕ} (s0 : Fin q) (kappa : K)
    (F : Config d N → ℝ) (X : Config d N) (s : Spin q N) : K :=
  if s = allSame s0 then F X • kappa else 0

def sewn {N : ℕ} (s0 : Fin q) (γ : ℝ → ℝ) (ell : ℝ) (kappa : K)
    (V : Config d N → Spin q N → K) (F : Config d N → ℝ)
    (X : Config d N) (s : Spin q N) : K :=
  clipped s0 γ ell V X s + filler s0 kappa F X s

theorem sin_vanishes {N : ℕ} {γ : ℝ → ℝ} {ell : ℝ}
    (hγ : ∀ t ≤ 1, γ t = 0) (hℓ : 0 < ell)
    {X : Config d N} (hX : radius X ≤ ell) :
    sn γ ell X = 0 := by
  have h : radius X / ell ≤ 1 := (div_le_iff₀ hℓ).2 (by simpa using hX)
  simp [sn, hγ _ h]

theorem split_preserves_mass {N : ℕ} (s0 : Fin q) (γ : ℝ → ℝ) (ell : ℝ)
    (V : Config d N → Spin q N → K) (X : Config d N) :
    spinMass (clipped s0 γ ell V X) + spinMass (removed s0 γ ell V X) =
    spinMass (V X) := by
  classical
  simp only [spinMass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s = allSame s0
  · simp only [clipped, removed, if_pos hs, real_smul_mass]
    have h : sn γ ell X ^ 2 + cs γ ell X ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    calc
      sn γ ell X ^ 2 * ‖V X s‖ ^ 2 + cs γ ell X ^ 2 * ‖V X s‖ ^ 2 =
          (sn γ ell X ^ 2 + cs γ ell X ^ 2) * ‖V X s‖ ^ 2 := by ring
      _ = ‖V X s‖ ^ 2 := by rw [h, one_mul]
  · simp [clipped, removed, hs]

private theorem mass_difference_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (a b : ι → ℝ) (h : ∀ j, j ≠ i → a j = b j) :
    (∑ j, a j) = (∑ j, b j) - b i + a i := by
  have he : (∑ j ∈ Finset.univ.erase i, a j) = ∑ j ∈ Finset.univ.erase i, b j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact h j (Finset.mem_erase.mp hj).1
  have hA := Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)
  have hB := Finset.sum_erase_add Finset.univ b (Finset.mem_univ i)
  linarith

/-- The literal finite-spin fibre norm splits without cross terms, with the
filler in an existing spin coordinate and one direction of the same Hilbert
space. The cross terms vanish by the actual diagonal-tube support. -/
theorem sewing_no_interference {N : ℕ} (s0 : Fin q) (γ : ℝ → ℝ)
    {ell : ℝ} (kappa : K) (hk : ‖kappa‖ = 1)
    (V : Config d N → Spin q N → K) (F : Config d N → ℝ)
    (hγ : ∀ t ≤ 1, γ t = 0) (hℓ : 0 < ell)
    (hF : ∀ X, ell < radius X → F X = 0)
    (X : Config d N) :
    spinMass (sewn s0 γ ell kappa V F X) =
       spinMass (clipped s0 γ ell V X) + F X ^ 2 := by
  classical
  by_cases hx : radius X ≤ ell
  · have hzero := sin_vanishes (X := X) hγ hℓ hx
    have he := mass_difference_one (allSame (N := N) s0)
      (fun s => ‖sewn s0 γ ell kappa V F X s‖ ^ 2)
      (fun s => ‖clipped s0 γ ell V X s‖ ^ 2) (by
        intro s hs
        simp [sewn, filler, hs])
    have hg : clipped s0 γ ell V X (allSame s0) = 0 := by simp [clipped, hzero]
    have ht : sewn s0 γ ell kappa V F X (allSame s0) = F X • kappa := by
      simp [sewn, filler, hg]
    simpa [spinMass, hg, ht, real_smul_mass, hk] using he
  · have hz : F X = 0 := hF X (lt_of_not_ge hx)
    have hfun : sewn s0 γ ell kappa V F X = clipped s0 γ ell V X := by
      funext s
      by_cases hs : s = allSame s0 <;> simp [sewn, filler, hs, hz]
    simp [hfun, hz]

/-- For any particle permutation, the sewn wave has the same exchange
character as its inputs (in particular the alternating character). -/
theorem sewing_exchange {N : ℕ} (s0 : Fin q) (γ : ℝ → ℝ) (ell : ℝ)
    (kappa : K) (V : Config d N → Spin q N → K) (F : Config d N → ℝ)
    (σ : Equiv.Perm (Fin N)) (weight : ℝ)
    (hV : ∀ X s, V (X ∘ σ) (s ∘ σ) = weight • V X s)
    (hF : ∀ X, F (X ∘ σ) = weight * F X)
    (X : Config d N) (s : Spin q N) :
    sewn s0 γ ell kappa V F (X ∘ σ) (s ∘ σ) =
      weight • sewn s0 γ ell kappa V F X s := by
  have hsn : sn γ ell (X ∘ σ) = sn γ ell X := by simp [sn, radius_perm]
  unfold sewn clipped filler
  by_cases hs : s = allSame s0
  · have ht : s ∘ σ = allSame s0 := (allSame_perm_iff σ s s0).2 hs
    simp only [if_pos hs, if_pos ht, hsn, hV X s, hF X, smul_add, smul_smul]
    rw [mul_comm (sn γ ell X) weight]
  · have ht : s ∘ σ ≠ allSame s0 := fun he => hs ((allSame_perm_iff σ s s0).1 he)
    simp only [if_neg hs, if_neg ht, hV X s, add_zero]

def rho (μ : Measure (Config d n)) (V : Config d (n+1) → Spin q (n+1) → K)
    (x : Position d) : ℝ :=
  ((n+1 : ℕ) : ℝ) * ∫ Y, spinMass (V (Fin.cons x Y)) ∂μ

def rhoScalar (μ : Measure (Config d n)) (F : Config d (n+1) → ℝ)
    (x : Position d) : ℝ :=
  ((n+1 : ℕ) : ℝ) * ∫ Y, F (Fin.cons x Y) ^ 2 ∂μ

theorem rho_parts (μ : Measure (Config d n)) (s0 : Fin q) (γ : ℝ → ℝ)
    (ell : ℝ) (V : Config d (n+1) → Spin q (n+1) → K) (x : Position d)
    (hG : Integrable (fun Y : Config d n => spinMass (clipped s0 γ ell V (Fin.cons x Y))) μ)
    (hB : Integrable (fun Y : Config d n => spinMass (removed s0 γ ell V (Fin.cons x Y))) μ) :
    rho μ (clipped s0 γ ell V) x + rho μ (removed s0 γ ell V) x = rho μ V x := by
  have hi : (∫ Y : Config d n, spinMass (clipped s0 γ ell V (Fin.cons x Y)) +
      spinMass (removed s0 γ ell V (Fin.cons x Y)) ∂μ) =
      ∫ Y : Config d n, spinMass (V (Fin.cons x Y)) ∂μ := by
    apply integral_congr_ae
    exact ae_of_all _ (fun Y => split_preserves_mass s0 γ ell V (Fin.cons x Y))
  unfold rho
  rw [integral_add hG hB] at hi
  rw [← mul_add, hi]

theorem rho_sewn (μ : Measure (Config d n)) (s0 : Fin q) (γ : ℝ → ℝ)
    {ell : ℝ} (kappa : K) (hk : ‖kappa‖ = 1)
    (V : Config d (n+1) → Spin q (n+1) → K) (F : Config d (n+1) → ℝ)
    (hγ : ∀ t ≤ 1, γ t = 0) (hℓ : 0 < ell)
    (hf_support : ∀ X, ell < radius X → F X = 0)
    (x : Position d)
    (hG : Integrable (fun Y : Config d n => spinMass (clipped s0 γ ell V (Fin.cons x Y))) μ)
    (hF : Integrable (fun Y : Config d n => F (Fin.cons x Y) ^ 2) μ) :
    rho μ (sewn s0 γ ell kappa V F) x =
      rho μ (clipped s0 γ ell V) x + rhoScalar μ F x := by
  have hi : (∫ Y : Config d n, spinMass (sewn s0 γ ell kappa V F (Fin.cons x Y)) ∂μ) =
      ∫ Y : Config d n, spinMass (clipped s0 γ ell V (Fin.cons x Y)) +
      F (Fin.cons x Y) ^ 2 ∂μ := by
    apply integral_congr_ae
    exact ae_of_all _ (fun Y => sewing_no_interference s0 γ kappa hk V F hγ hℓ
      hf_support (Fin.cons x Y))
  unfold rho rhoScalar
  rw [hi, integral_add hG hF, mul_add]

/-- The density part of the actual finite-spin repair map (1). The starting
cut-off wave V, initial residual w0, and pure localized filler are supplied
by Lemmas 4 and 3, with their actual identities. The proof works in the
original spin register and auxiliary space, without mixed states. -/
theorem exact_repair_density_ae
    (ν : Measure (Position d)) (μ : Measure (Config d n))
    (s0 : Fin q) (γ : ℝ → ℝ) {ell : ℝ} (kappa : K) (hk : ‖kappa‖ = 1)
    (V : Config d (n+1) → Spin q (n+1) → K) (F : Config d (n+1) → ℝ)
    (s w0 : Position d → ℝ)
    (hγ : ∀ t ≤ 1, γ t = 0) (hℓ : 0 < ell)
    (hf_support : ∀ X, ell < radius X → F X = 0)
    (hG : ∀ᵐ x ∂ν, Integrable
      (fun Y : Config d n => spinMass (clipped s0 γ ell V (Fin.cons x Y))) μ)
    (hB : ∀ᵐ x ∂ν, Integrable
      (fun Y : Config d n => spinMass (removed s0 γ ell V (Fin.cons x Y))) μ)
    (hF : ∀ᵐ x ∂ν, Integrable (fun Y : Config d n => F (Fin.cons x Y) ^ 2) μ)
    (hw0 : ∀ᵐ x ∂ν, (w0 x) ^ 2 = (s x) ^ 2 - rho μ V x)
    (hf_density : ∀ᵐ x ∂ν, rhoScalar μ F x =
      (w0 x) ^ 2 + rho μ (removed s0 γ ell V) x)
    (hs : ∀ᵐ x ∂ν, 0 ≤ s x) :
    ∀ᵐ x ∂ν, Real.sqrt (rho μ (sewn s0 γ ell kappa V F) x) = s x := by
  filter_upwards [hG, hB, hF, hw0, hf_density, hs] with x hg hb hf hw hfd hxs
  have hp := rho_parts μ s0 γ ell V x hg hb
  have hsewn := rho_sewn μ s0 γ kappa hk V F hγ hℓ hf_support x hg hf
  rw [hfd, hw] at hsewn
  have e : rho μ (sewn s0 γ ell kappa V F) x = (s x) ^ 2 := by linarith
  rw [e]
  exact Real.sqrt_sq hxs

#print axioms LiebFiniteSpinSewing.split_preserves_mass
#print axioms LiebFiniteSpinSewing.sewing_no_interference
#print axioms LiebFiniteSpinSewing.sewing_exchange
#print axioms LiebFiniteSpinSewing.exact_repair_density_ae

end LiebFiniteSpinSewing
