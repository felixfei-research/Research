import MZRealBernsteinModelDraft
import Mathlib.Analysis.CStarAlgebra.Matrix

open scoped ComplexConjugate BigOperators Matrix
namespace MZResidue.FiniteAuxiliary
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 170000

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
local notation "E" => EuclideanSpace ℂ I
local notation "Mat" => Matrix I I ℂ
local notation "op" => Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)

noncomputable def euclideanConj : E →L[ℝ] E :=
  let e : E ≃L[ℝ] (I→ℂ) := PiLp.continuousLinearEquiv 2 ℝ (β := fun _ => ℂ)
  e.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i : I =>
      Complex.conjCLE.toContinuousLinearMap.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℂ) i)).comp e.toContinuousLinearMap)

theorem euclidean_conj_apply (v : E) (i : I) : euclideanConj v i=star (v i) := rfl

theorem euclidean_conj_involutive : Function.Involutive (euclideanConj (I := I)) := by
  intro v
  ext i
  simp [euclidean_conj_apply]

theorem euclidean_conj_smul (a : ℂ) (v : E) :
    euclideanConj (a • v)=star a • euclideanConj v := by
  ext i
  simp [euclidean_conj_apply,star_mul,mul_comm]

theorem euclidean_conj_matrix (A B : Mat) (h : ∀ i j,star (B i j)=A i j) (v : E) :
    euclideanConj (op B v) = op A (euclideanConj v) := by
  ext i
  rw [euclidean_conj_apply]
  change star ((WithLp.ofLp (op B v)) i) = (WithLp.ofLp (op A (euclideanConj v))) i
  rw [Matrix.ofLp_toEuclideanCLM,Matrix.ofLp_toEuclideanCLM]
  simp [Matrix.mulVec,dotProduct,map_sum,star_mul,h,euclidean_conj_apply,mul_comm]

theorem real_log_samples (K : ℝ→Mat) (hK : ∀ t≥0,∀ i j,star (K t i j)=K t i j)
    (β s : ℝ) (hβ : 0<β) (hs₁ : s≤1) (v : E) :
    euclideanConj (Bernstein.logScale β 1 (fun t => op (K t)) s v)=
      Bernstein.logScale β 1 (fun t => op (K t)) s (euclideanConj v) := by
  by_cases hs : 0<s
  · rw [Bernstein.logScale,if_pos hs]
    simp only [ContinuousLinearMap.smul_apply,map_smul]
    have ht : 0≤(-β⁻¹)*Real.log s := mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (inv_nonneg.mpr hβ.le)) (Real.log_nonpos hs.le hs₁)
    rw [euclidean_conj_matrix _ _ (hK _ ht)]
  · simp [Bernstein.logScale,hs]

/-- Section 6.3 for real resolved matrices and actual conjugate-paired pole
data, with true Bernstein samples of the supplied real fast kernel. -/
theorem real_euclidean_bernstein_rollout (D : Mat) (Kf : ℝ→Mat) (R : J→Mat)
    (ω : J→ℂ) (σ : J≃J) (hσ : Function.Involutive σ)
    (hω : ∀ j,ω (σ j)=star (ω j))
    (hR : ∀ j i k,star (R (σ j) i k)=R j i k)
    (hD : ∀ i k,star (D i k)=D i k)
    (hKf : ∀ t≥0,∀ i k,star (Kf t i k)=Kf t i k)
    (β : ℝ) (hβ : 0<β) (n : ℕ) :
    let Sj := euclideanConj (I := I)
    let r := fun j => op (R j)
    let Cj := modelConjugation r Sj σ (fun j v => euclidean_conj_matrix _ _ (hR j) v) n
    let T := Bernstein.logScale β 1 (fun t=> op (Kf t))
    let A := modelGenerator (op D) r ω β n T
    ∃ Ar : fixedReal Cj →L[ℝ] fixedReal Cj,
      Module.finrank ℝ (fixedReal Cj)=Fintype.card I+
        (∑ j : J,Module.finrank ℂ (LinearMap.range (r j).toLinearMap))+(n+1)*Fintype.card I ∧
      ∃ input : fixedReal Sj → fixedReal Cj,∀ v : fixedReal Sj,∀ t≥0,
        (input v : BernsteinState r n)=((v:E),0) ∧
        (flow Ar t (input v) : BernsteinState r n)=flow A t ((v:E),0) ∧
        Sj ((flow A t ((v:E),0)).1)=(flow A t ((v:E),0)).1 := by
  intro Sj r Cj T A
  have hdim : Module.finrank ℂ E=Fintype.card I :=
    Module.finrank_eq_card_basis (EuclideanSpace.basisFun I ℂ).toBasis
  rw [←hdim]
  exact actual_real_bernstein_model (op D) r ω Sj σ
    (fun j v => euclidean_conj_matrix _ _ (hR j) v) hω hσ euclidean_conj_involutive
    euclidean_conj_smul (fun v => euclidean_conj_matrix _ _ hD v) β n T (fun j v => real_log_samples Kf hKf β (bernstein.z j) hβ (bernstein.z j).property.2 v)

#print axioms real_euclidean_bernstein_rollout
end MZResidue.FiniteAuxiliary
