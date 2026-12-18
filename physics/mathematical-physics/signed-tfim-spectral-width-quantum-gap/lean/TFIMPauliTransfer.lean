import TFIMTrotterTraceLimit
import TFIMIsingChain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

namespace SignedTFIM
open scoped Matrix BigOperators Topology Matrix.Norms.Operator

noncomputable def singleSpinTransfer (u : ℝ) (a b : Bool) : ℝ :=
  if a=b then Real.cosh u else Real.sinh u

theorem singleSpinTransfer_derivative (B t : ℝ) (a b : Bool) :
    HasDerivAt (fun s => singleSpinTransfer (B*s) a b)
      (B*singleSpinTransfer (B*t) (!a) b) t := by
  have hc : HasDerivAt (fun s : ℝ => Real.cosh (B*s)) (B*Real.sinh (B*t)) t := by
    simpa only [Function.comp_apply,mul_one,mul_comm (Real.sinh (B*t)) B] using
      (Real.hasDerivAt_cosh (B*t)).comp t ((hasDerivAt_id t).const_mul B)
  have hs : HasDerivAt (fun s : ℝ => Real.sinh (B*s)) (B*Real.cosh (B*t)) t := by
    simpa only [Function.comp_apply,mul_one,mul_comm (Real.cosh (B*t)) B] using
      (Real.hasDerivAt_sinh (B*t)).comp t ((hasDerivAt_id t).const_mul B)
  cases a <;> cases b <;> simp [singleSpinTransfer] <;> first | exact hc | exact hs

noncomputable def independentSpinTransfer {N : Type*} [Fintype N] (B : N → ℝ) (t : ℝ) :
    Matrix (N → Bool) (N → Bool) ℝ := fun x y => ∏ i, singleSpinTransfer (B i*t) (x i) (y i)

theorem independentSpinTransfer_zero {N : Type*} [Fintype N] [DecidableEq N] (B : N → ℝ) :
    independentSpinTransfer B 0 = 1 := by
  classical
  ext x y
  by_cases h : x=y
  · subst y; simp [independentSpinTransfer,singleSpinTransfer]
  · rw [Matrix.one_apply_ne h]
    have hh : ∃ i, x i ≠ y i := by
      by_contra hn
      apply h
      funext i
      by_contra hi
      exact hn ⟨i,hi⟩
    obtain ⟨i,hi⟩ := hh
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [singleSpinTransfer,hi])

theorem transverseGenerator_mul_transfer {N : Type*} [Fintype N] [DecidableEq N]
    (B : N → ℝ) (t : ℝ) (x y : N → Bool) :
    (transverseGenerator B * independentSpinTransfer B t) x y =
      ∑ i, B i * independentSpinTransfer B t (flipSite i x) y := by
  classical
  rw [Matrix.mul_apply]
  simp only [transverseGenerator,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul,zero_mul]
  simpa using (Finset.sum_ite_eq' (s := (Finset.univ : Finset (N → Bool))) (a := flipSite i x)
    (b := fun j => B i*independentSpinTransfer B t j y))

theorem independentSpinTransfer_flip_factor {N : Type*} [Fintype N] [DecidableEq N]
    (B : N → ℝ) (t : ℝ) (x y : N → Bool) (i : N) :
    independentSpinTransfer B t (flipSite i x) y =
      singleSpinTransfer (B i*t) (!x i) (y i) *
        ∏ j ∈ Finset.univ.erase i, singleSpinTransfer (B j*t) (x j) (y j) := by
  unfold independentSpinTransfer
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [flipSite,Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem independentSpinTransfer_entry_derivative {N : Type*} [Fintype N] [DecidableEq N]
    (B : N → ℝ) (t : ℝ) (x y : N → Bool) :
    HasDerivAt (fun s => independentSpinTransfer B s x y)
      ((transverseGenerator B * independentSpinTransfer B t) x y) t := by
  classical
  have h := HasDerivAt.fun_finset_prod (u := (Finset.univ : Finset N))
    (fun i _ => singleSpinTransfer_derivative (B i) t (x i) (y i))
  convert h using 1
  rw [transverseGenerator_mul_transfer]
  apply Finset.sum_congr rfl
  intro i _
  rw [independentSpinTransfer_flip_factor]
  simp only [smul_eq_mul]
  ring

noncomputable def matrixFromEntries {σ : Type*} [Fintype σ] [DecidableEq σ] :
    (σ → σ → ℝ) →L[ℝ] Matrix σ σ ℝ :=
  ({toFun := Matrix.of, map_add' := by intros; rfl, map_smul' := by intros; rfl} :
    (σ → σ → ℝ) →ₗ[ℝ] Matrix σ σ ℝ).toContinuousLinearMap

theorem independentSpinTransfer_matrix_derivative {N : Type*} [Fintype N] [DecidableEq N]
    (B : N → ℝ) (t : ℝ) :
    HasDerivAt (fun s => independentSpinTransfer B s)
      (transverseGenerator B * independentSpinTransfer B t) t := by
  let Φ : ℝ → ((N → Bool) → (N → Bool) → ℝ) := fun s x y => independentSpinTransfer B s x y
  let Ψ : (N → Bool) → (N → Bool) → ℝ := fun x y =>
    (transverseGenerator B * independentSpinTransfer B t) x y
  have HH : HasDerivAt Φ Ψ t :=
    hasDerivAt_pi.mpr (fun x => hasDerivAt_pi.mpr (fun y => independentSpinTransfer_entry_derivative B t x y))
  have HR := (matrixFromEntries (σ := (N → Bool))).hasFDerivAt.comp_hasDerivAt t HH
  exact HR

theorem normedExp_eq_of_linearODE {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A : 𝔸) (T : ℝ → 𝔸) (h0 : T 0=1)
    (hT : ∀ s : ℝ, HasDerivAt T (A*T s) s) (t : ℝ) :
    NormedSpace.exp ℝ (t • A) = T t := by
  let F := fun s : ℝ => NormedSpace.exp ℝ (s • (-A))*T s
  have hF (s : ℝ) : HasDerivAt F 0 s := by
    have H := (hasDerivAt_exp_smul_const (-A) s).mul (hT s)
    convert H using 1
    simp only [mul_neg,neg_mul, mul_assoc,neg_add_cancel]
  have ht := is_const_of_deriv_eq_zero (fun x => (hF x).differentiableAt) (fun x => (hF x).deriv) t 0
  have hconst : NormedSpace.exp ℝ (t • (-A))*T t=1 := by simpa [F,NormedSpace.exp_zero,h0] using ht
  have hInv : NormedSpace.exp ℝ (t • A)*NormedSpace.exp ℝ (t • (-A))=1 := by
    rw [smul_neg,← NormedSpace.exp_add_of_commute (Commute.refl (t • A)).neg_right,add_neg_cancel,
      NormedSpace.exp_zero]
  calc
    _ = NormedSpace.exp ℝ (t • A)*(NormedSpace.exp ℝ (t • (-A))*T t) := by rw [hconst,mul_one]
    _ = T t := by rw [← mul_assoc,hInv,one_mul]

theorem transverseExponential_eq_spinTransfer {N : Type*} [Fintype N] [DecidableEq N] (B : N → ℝ) (t : ℝ) :
    NormedSpace.exp ℝ (t • transverseGenerator B)=independentSpinTransfer B t :=
  normedExp_eq_of_linearODE _ _ (independentSpinTransfer_zero B)
    (independentSpinTransfer_matrix_derivative B) t


noncomputable def spinTransferScalar (u : ℝ) :=
  Real.cosh u * Real.exp (-(trotterTimeCoupling u))

theorem singleSpinTransfer_ising (u : ℝ) (hu : 0 < u) (a b : Bool) :
    singleSpinTransfer u a b =
      spinTransferScalar u*Real.exp (trotterTimeCoupling u*spinValue a*spinValue b) := by
  let K := trotterTimeCoupling u
  have hK : 2*K=Real.log (Real.cosh u/Real.sinh u) := by dsimp [K,trotterTimeCoupling]; ring
  have hE : Real.exp (2*K) = Real.cosh u/Real.sinh u :=
    hK ▸ (Real.exp_log (div_pos (Real.cosh_pos _) (Real.sinh_pos_iff.mpr hu)))
  have h1 : Real.exp (-K)*Real.exp K=1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have h2 : Real.cosh u*(Real.exp (-K)*Real.exp (-K))=Real.sinh u := by
    rw [← Real.exp_add,show -K+-K= -(2*K) by ring,Real.exp_neg,hE,inv_div]
    field_simp [(Real.cosh_pos u).ne']
  change singleSpinTransfer u a b = (Real.cosh u * Real.exp (-K))*Real.exp (K*spinValue a*spinValue b)
  cases a <;> cases b <;> simp [singleSpinTransfer,spinValue,mul_assoc,h1,h2]

noncomputable def spatialAction {N : Type*} [Fintype N] (J : Matrix N N ℝ) (h : N → ℝ)
    (y : N → Bool) :=
  (∑ i, h i*spinZ y i)+1/2*(∑ i, ∑ j, J i j*spinZ y i*spinZ y j)

theorem diagonalSpatialExp {N : Type*} [Fintype N] [DecidableEq N]
    (J : Matrix N N ℝ) (h : N → ℝ) (E δ : ℝ) :
    NormedSpace.exp ℝ (δ • (spatialGenerator J h+E • (1 : Matrix (N → Bool) (N → Bool) ℝ))) =
      Matrix.diagonal (fun y => Real.exp (δ*(spatialAction J h y+E))) := by
  have H : spatialGenerator J h+E • (1 : Matrix (N → Bool) (N → Bool) ℝ) =
      Matrix.diagonal (fun x => spatialAction J h x+E) := by
    rw [spatialGenerator,Matrix.smul_one_eq_diagonal,Matrix.diagonal_add]
    rfl
  rw [H,← Matrix.diagonal_smul,Matrix.exp_diagonal]
  congr 1
  funext y
  rw [Pi.coe_exp,← Real.exp_eq_exp_ℝ]
  rfl

theorem tfim_trotterStep_ising_kernel {N : Type*} [Fintype N] [DecidableEq N]
    (J : Matrix N N ℝ) (h B : N → ℝ) (hB : ∀ i, 0 < B i) (E δ : ℝ) (hδ : 0 < δ)
    (x y : N → Bool) :
    matrixTrotterStep (transverseGenerator B) (spatialGenerator J h+E • 1) δ x y =
      (∏ i, spinTransferScalar (B i*δ)) *
        Real.exp (δ*(spatialAction J h y+E)+
          ∑ i, trotterTimeCoupling (B i*δ)*spinValue (x i)*spinValue (y i)) := by
  unfold matrixTrotterStep
  rw [transverseExponential_eq_spinTransfer,diagonalSpatialExp,Matrix.mul_diagonal,
    Real.exp_add,Real.exp_sum]
  unfold independentSpinTransfer
  simp_rw [singleSpinTransfer_ising _ (mul_pos (hB _) hδ)]
  rw [Finset.prod_mul_distrib]
  ring

#print axioms tfim_trotterStep_ising_kernel
#print axioms transverseExponential_eq_spinTransfer
end SignedTFIM
