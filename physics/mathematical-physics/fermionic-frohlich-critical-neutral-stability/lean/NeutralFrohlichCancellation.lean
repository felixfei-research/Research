import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open MeasureTheory Finset
open scoped InnerProductSpace
noncomputable section

namespace NeutralFrohlich

abbrev Position := EuclideanSpace ℝ (Fin 3)

def rieszField (x y : Position) : ℝ :=
  ((Real.sqrt Real.pi)^3)⁻¹ * (‖y-x‖^2)⁻¹

def pairSum (s : Finset ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ i < j), f i j

def scalarKernel (L Q : ℕ → Position → ℝ) (i j : ℕ) (y : Position) : ℝ :=
  L i y * L j y + Q i y * L j y + Q j y * L i y

def shiftedScalar (s : Finset ℕ) (L Q : ℕ → Position → ℝ) (y : Position) : ℝ :=
  (∑ i ∈ s, L i y)^2 + 2*(∑ i ∈ s,Q i y)*(∑ i ∈ s,L i y)

private theorem double_mul (s : Finset ℕ) (a b : ℕ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s,a i*b j) = (∑ i ∈ s,a i)*(∑ j ∈ s,b j) := by
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem scalarKernel_sum (s : Finset ℕ) (L Q : ℕ → Position → ℝ) (y : Position) :
    shiftedScalar s L Q y = ∑ i ∈ s, ∑ j ∈ s,scalarKernel L Q i j y := by
  have hs : (∑ i ∈ s, ∑ j ∈ s,Q j y*L i y) =
      (∑ i ∈ s,Q i y)*(∑ j ∈ s,L j y) := by
    rw [Finset.sum_comm]
    exact double_mul s _ _
  unfold scalarKernel shiftedScalar
  simp only [Finset.sum_add_distrib]
  rw [double_mul s (fun i ↦ L i y) (fun j ↦ L j y),
    double_mul s (fun i ↦ Q i y) (fun j ↦ L j y),hs]
  ring

private theorem symmetric_double (s : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    (∑ i ∈ s, ∑ j ∈ s,f i j) = (∑ i ∈ s,f i i)+2*pairSum s f := by
  classical
  have hsplit (i j : ℕ) : f i j =
      (if j = i then f i j else 0)+(if i < j then f i j else 0)+(if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h,h.ne.symm,not_lt_of_ge h.le]
    · subst j
      simp
    · simp [h,h.ne,not_lt_of_ge h.le]
  have hdec :
      (∑ i ∈ s, ∑ j ∈ s,f i j) =
        (∑ i ∈ s, ∑ j ∈ s,(if j = i then f i j else 0))+
        (∑ i ∈ s, ∑ j ∈ s,(if i < j then f i j else 0))+
        (∑ i ∈ s, ∑ j ∈ s,(if j < i then f i j else 0)) := by
    symm
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact (hsplit i j).symm
  have hdiag : (∑ i ∈ s, ∑ j ∈ s,(if j = i then f i j else 0)) = ∑ i ∈ s,f i i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.sum_ite_eq',if_pos hi]
  have hu : (∑ i ∈ s, ∑ j ∈ s,(if i < j then f i j else 0)) = pairSum s f := by
    unfold pairSum
    simp only [Finset.sum_filter]
  have hd : (∑ i ∈ s, ∑ j ∈ s,(if j < i then f i j else 0)) = pairSum s f := by
    rw [Finset.sum_comm, ← hu]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hf j i]
  rw [hdec,hdiag,hu,hd]
  ring

/-- Section 4.2: the actual normalized inverse-square phonon fields cancel
the pair term exactly. The known pairwise Riesz identity (2.1) and integrable
products of the actual short and long pieces are the explicit analytic inputs. -/
theorem coulomb_scalar_cancel (s : Finset ℕ) (x : ℕ → Position)
    (L Q : ℕ → Position → ℝ)
    (hresolve : ∀ i ∈ s, ∀ y, rieszField (x i) y = L i y + Q i y)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ y, Q i y*Q j y = 0)
    (hLL : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun y ↦ L i y*L j y))
    (hQL : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun y ↦ Q i y*L j y))
    (hRiesz : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (∫ y, rieszField (x i) y*rieszField (x j) y) = ‖x i-x j‖⁻¹) :
    (∫ y, shiftedScalar s L Q y) =
      (∑ i ∈ s, ∫ y, (L i y)^2 + 2*Q i y*L i y) +
        2*pairSum s (fun i j ↦ ‖x i-x j‖⁻¹) := by
  let f (i j : ℕ) := ∫ y, scalarKernel L Q i j y
  have hsym (i j : ℕ) : f i j = f j i := by
    apply integral_congr_ae
    apply ae_of_all volume
    intro y
    unfold scalarKernel
    ring
  have hiK : ∀ i ∈ s, ∀ j ∈ s, Integrable (scalarKernel L Q i j) := by
    intro i hi j hj
    exact ((hLL i hi j hj).add (hQL i hi j hj)).add (hQL j hj i hi)
  have hiS : ∀ i ∈ s, Integrable (fun y ↦ ∑ j ∈ s, scalarKernel L Q i j y) :=
    fun i hi ↦ integrable_finset_sum s (hiK i hi)
  have hInt : (∫ y, shiftedScalar s L Q y) = ∑ i ∈ s,∑ j ∈ s,f i j := by
    calc
      (∫ y, shiftedScalar s L Q y) = ∫ y,∑ i ∈ s,∑ j ∈ s,scalarKernel L Q i j y :=
        integral_congr_ae (ae_of_all volume (scalarKernel_sum s L Q))
      _ = _ := by
        rw [integral_finset_sum s hiS]
        apply Finset.sum_congr rfl
        intro i hi
        exact integral_finset_sum s (hiK i hi)
  have hd : (∑ i ∈ s,f i i) = ∑ i ∈ s,∫ y,(L i y)^2+2*Q i y*L i y := by
    apply Finset.sum_congr rfl
    intro i hi
    apply integral_congr_ae
    apply ae_of_all volume
    intro y
    unfold scalarKernel
    ring
  have hp : pairSum s f = pairSum s (fun i j ↦ ‖x i - x j‖⁻¹) := by
    unfold pairSum
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hjs,hij⟩ := Finset.mem_filter.mp hj
    calc
      f i j = ∫ y, rieszField (x i) y*rieszField (x j) y := by
        apply integral_congr_ae
        apply ae_of_all volume
        intro y
        change scalarKernel L Q i j y = rieszField (x i) y * rieszField (x j) y
        rw [hresolve i hi y,hresolve j hjs y]
        unfold scalarKernel
        have hz := hdisj i hi j hjs (ne_of_lt hij) y
        linear_combination -hz
      _ = _ := hRiesz i hi j hjs (ne_of_lt hij)
  rw [hInt,symmetric_double s f hsym,hd,hp]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The exact shifted annihilation field identity, on the underlying real Hilbert
space of the Fock factor. Here lambda equals sqrt(alpha). -/
theorem shifted_field_fiber (a ψ : F) (lam L Q : ℝ) (hψ : ‖ψ‖ = 1) :
    ‖a‖^2 + 2*lam*(L+Q)*⟪a,ψ⟫_ℝ =
      ‖a+(lam*L) • ψ‖^2 + 2*lam*Q*⟪a+(lam*L) • ψ,ψ⟫_ℝ
        - lam^2*(L^2+2*Q*L) := by
  simp only [norm_add_sq_real,real_inner_smul_right,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_mul_norm,norm_smul,Real.norm_eq_abs,hψ,mul_one,mul_pow,sq_abs]
  ring

/-- The resulting literal fiber identity (4.1)--(4.2): all inter-electron Coulomb
terms at U=2*lambda^2 are gone before any relative form estimate.
On the paper's core the displayed real Hilbert-valued a is y ↦ a(y) psi. -/
theorem exact_neutral_fiber
    (s : Finset ℕ) (x : ℕ → Position) (L Q : ℕ → Position → ℝ)
    (a : Position → F) (ψ : F) (lam : ℝ)
    (hψ : ‖ψ‖ = 1)
    (hresolve : ∀ i ∈ s, ∀ y, rieszField (x i) y = L i y + Q i y)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ y, Q i y*Q j y = 0)
    (hLL : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun y ↦ L i y*L j y))
    (hQL : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun y ↦ Q i y*L j y))
    (hRiesz : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (∫ y, rieszField (x i) y*rieszField (x j) y) = ‖x i-x j‖⁻¹)
    (hG : Integrable (fun y ↦ ‖a y + (lam*(∑ i ∈ s,L i y)) • ψ‖^2))
    (hB : Integrable (fun y ↦ 2*lam*(∑ i ∈ s,Q i y)*
      ⟪a y + (lam*(∑ i ∈ s,L i y)) • ψ,ψ⟫_ℝ)) :
    (∫ y, ‖a y‖^2 + 2*lam*(∑ i ∈ s,rieszField (x i) y)*⟪a y,ψ⟫_ℝ)
       + 2*lam^2*pairSum s (fun i j ↦ ‖x i-x j‖⁻¹)
    = (∫ y, ‖a y + (lam*(∑ i ∈ s,L i y)) • ψ‖^2)
      + (∫ y, 2*lam*(∑ i ∈ s,Q i y)*
        ⟪a y + (lam*(∑ i ∈ s,L i y)) • ψ,ψ⟫_ℝ)
      - lam^2*(∑ i ∈ s,∫ y,(L i y)^2+2*Q i y*L i y) := by
  let G (y : Position) := ‖a y + (lam*(∑ i ∈ s,L i y)) • ψ‖^2
  let H (y : Position) := 2*lam*(∑ i ∈ s,Q i y)*
        ⟪a y + (lam*(∑ i ∈ s,L i y)) • ψ,ψ⟫_ℝ
  have hS : Integrable (shiftedScalar s L Q) := by
    refine (integrable_finset_sum s (f := fun i y ↦ ∑ j ∈ s,scalarKernel L Q i j y) ?_).congr ?_
    · intro i hi
      apply integrable_finset_sum s
      intro j hj
      exact ((hLL i hi j hj).add (hQL i hi j hj)).add (hQL j hj i hi)
    · exact ae_of_all volume (fun y ↦ (scalarKernel_sum s L Q y).symm)
  have hp (y : Position) : ∑ i ∈ s,rieszField (x i) y =
      (∑ i ∈ s,L i y)+(∑ i ∈ s,Q i y) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact hresolve i hi y
  have hpoint (y : Position) :
      ‖a y‖^2 + 2*lam*(∑ i ∈ s,rieszField (x i) y)*⟪a y,ψ⟫_ℝ =
      G y+H y-lam^2*shiftedScalar s L Q y := by
    rw [hp]
    exact shifted_field_fiber (a y) ψ lam _ _ hψ
  have hGG : Integrable G := hG
  have hHH : Integrable H := hB
  have hsub :
      (∫ y, G y+H y-lam^2*shiftedScalar s L Q y) =
        (∫ y, G y+H y) - (∫ y, lam^2*shiftedScalar s L Q y) :=
    integral_sub (f := fun y ↦ G y+H y) (g := fun y ↦ lam^2*shiftedScalar s L Q y)
      (hGG.add hHH) (hS.const_mul (lam^2))
  have hadd : (∫ y,G y+H y) = (∫ y,G y)+(∫ y,H y) := integral_add hGG hHH
  have hmul : (∫ y,lam^2*shiftedScalar s L Q y) =
      lam^2*(∫ y,shiftedScalar s L Q y) := integral_const_mul (lam^2) (shiftedScalar s L Q)
  rw [integral_congr_ae (ae_of_all volume hpoint),hsub,hadd,hmul]
  rw [coulomb_scalar_cancel s x L Q hresolve hdisj hLL hQL hRiesz]
  change _ = (∫ y, G y)+(∫ y,H y) - _
  ring

end NeutralFrohlich

#print axioms NeutralFrohlich.coulomb_scalar_cancel
#print axioms NeutralFrohlich.exact_neutral_fiber
