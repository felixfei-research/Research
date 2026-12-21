import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All-frequency periodic exterior gauge in Fourier sequence coordinates.

The actual operators on the real exterior algebra are multiplication by
the frequency vector and left contraction by its Euclidean covector.
For a Hilbert coordinate realization with the standard adjoint pairing,
the all-frequency L² gauge is orthogonal/nonexpansive, preserves the
exterior derivative coefficients and the H¹ weighted space, and preserves
the reality condition of Fourier coefficients. The Hilbert realization
of the actual exterior pairing and equivalence to weak exterior
derivatives on the geometric torus are explicitly outside the file. -/
noncomputable section
namespace PeriodicExteriorGauge
open scoped BigOperators InnerProductSpace ENNReal

abbrev Freq (n : ℕ) := Fin n → ℤ
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Forms (n : ℕ) := ExteriorAlgebra ℝ (Vec n)
abbrev Hilb (n : ℕ) := EuclideanSpace ℝ (Finset (Fin n))

variable {n : ℕ}

def freqVec (k : Freq n) : Vec n := fun j => (k j:ℝ)

def freqDual (k : Freq n) : Module.Dual ℝ (Vec n) where
  toFun v := ∑ j, (k j:ℝ)*v j
  map_add' v w := by simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

def q (k : Freq n) : ℝ := ∑ j, (k j:ℝ)^2

lemma dual_vector (k : Freq n) : freqDual k (freqVec k) = q k := by
  simp [freqDual,freqVec,q,pow_two]

lemma q_ne_zero (k : Freq n) (hk : k ≠ 0) : q k ≠ 0 := by
  intro h
  have hzero : ∀ j : Fin n, ((k j:ℤ):ℝ)^2=0 :=
    fun j => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((k i:ℤ):ℝ))).mp
      h j (Finset.mem_univ _)
  apply hk
  funext j
  have hj : ((k j:ℤ):ℝ)=0 := pow_eq_zero (hzero j)
  change k j = 0
  exact_mod_cast hj

def W (k : Freq n) (x : Forms n) : Forms n := ExteriorAlgebra.ι ℝ (freqVec k) * x

def C (k : Freq n) : Forms n →ₗ[ℝ] Forms n :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (Vec n))) (freqDual k)

lemma W_smul (k : Freq n) (a : ℝ) (x : Forms n) : W k (a • x) = a • W k x :=
  Algebra.mul_smul_comm _ _ _

lemma W_sub (k : Freq n) (x y : Forms n) : W k (x-y) = W k x-W k y := by
  simp [W,mul_sub]

lemma W_zero_mode (x : Forms n) : W (0 : Freq n) x=0 := by
  have hz : freqVec (0 : Freq n) = 0 := by
    funext j
    simp [freqVec]
  simp [W,hz]

lemma W_twice (k : Freq n) (x : Forms n) : W k (W k x)=0 := by
  simp only [W,← mul_assoc,ExteriorAlgebra.ι_sq_zero,zero_mul]

lemma C_twice (k : Freq n) (x : Forms n) : C k (C k x)=0 :=
  CliffordAlgebra.contractLeft_contractLeft (Q := (0 : QuadraticForm ℝ (Vec n))) (freqDual k) x

/-- The exact creation/contraction identity on the full actual exterior algebra. -/
theorem cartan_mode (k : Freq n) (x : Forms n) :
    C k (W k x) = q k • x-W k (C k x) := by
  simpa only [W,C,dual_vector] using
    (CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm ℝ (Vec n)))
      (freqDual k) (freqVec k) x)

def extPi (k : Freq n) (x : Forms n) : Forms n := by
  classical
  exact if k=0 then 0 else (q k)⁻¹ • C k (W k x)

lemma extPi_zero_mode (x : Forms n) : extPi (0 : Freq n) x=0 := by
  simp [extPi]

lemma extPi_coclosed (k : Freq n) (x : Forms n) : C k (extPi k x)=0 := by
  classical
  by_cases hk : k=0
  · simp [extPi,hk]
  · simp [extPi,hk,C_twice]

lemma extPi_fixes (k : Freq n) (hk : k≠0) (x : Forms n) (hc : C k x=0) :
    extPi k x=x := by
  classical
  rw [extPi,if_neg hk,cartan_mode,hc]
  change (q k)⁻¹ • (q k • x-ExteriorAlgebra.ι ℝ (freqVec k)*0)=x
  rw [mul_zero,sub_zero,smul_smul,inv_mul_cancel₀ (q_ne_zero k hk),one_smul]

lemma complement_exact (k : Freq n) (hk : k≠0) (x : Forms n) :
    x-extPi k x = (q k)⁻¹ • W k (C k x) := by
  classical
  rw [extPi,if_neg hk,cartan_mode,smul_sub,smul_smul,inv_mul_cancel₀ (q_ne_zero k hk),one_smul]
  abel

/-- Exact exterior differentiation is unchanged at every frequency. -/
theorem extPi_preserves_exterior_derivative (k : Freq n) (x : Forms n) :
    W k (extPi k x)=W k x := by
  by_cases hk : k=0
  · subst k
    simp [W_zero_mode]
  · have h := congrArg (W k) (complement_exact k hk x)
    rw [W_sub,W_smul,W_twice,smul_zero] at h
    exact (sub_eq_zero.mp h).symm

lemma freqVec_neg (k : Freq n) : freqVec (-k) = -freqVec k := by
  funext j
  simp [freqVec]

lemma freqDual_neg (k : Freq n) : freqDual (-k) = -freqDual k := by
  ext x
  simp [freqDual,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]

lemma q_neg (k : Freq n) : q (-k) = q k := by
  simp [q,Pi.neg_apply]

lemma W_neg_frequency (k : Freq n) (x : Forms n) : W (-k) x = -W k x := by
  simp [W,freqVec_neg,neg_mul]

lemma C_neg_frequency (k : Freq n) (x : Forms n) : C (-k) x = -C k x := by
  simp [C,freqDual_neg,LinearMap.neg_apply]

lemma extPi_even (k : Freq n) (x : Forms n) : extPi (-k) x=extPi k x := by
  classical
  by_cases hk : k=0
  · simp [hk,extPi]
  · have hn : -k≠0 := fun h => hk (neg_eq_zero.mp h)
    simp [extPi,hk,hn,q_neg,C_neg_frequency,W_neg_frequency]

lemma extPi_sub (k : Freq n) (x y : Forms n) : extPi k (x-y)=extPi k x-extPi k y := by
  classical
  by_cases hk : k=0
  · simp [extPi,hk]
  · simp [extPi,hk,W_sub,map_sub,smul_sub]

lemma extPi_neg_input (k : Freq n) (x : Forms n) : extPi k (-x)= -extPi k x := by
  classical
  by_cases hk : k=0
  · simp [extPi,hk]
  · simp [extPi,hk,W,mul_neg,smul_neg]

/-- Interface to exterior coefficients with their Euclidean pairing.
The adjointness statement is explicit; this file does not construct the
isometric exterior coefficient basis from scratch. -/
structure ExteriorCoordinates (n : ℕ) where
  identify : Forms n ≃ₗ[ℝ] Hilb n
  adjoint : ∀ (k : Freq n) (x y : Forms n),
    ⟪identify (W k x), identify y⟫_ℝ =
      ⟪identify x, identify (C k y)⟫_ℝ

def coefficientPi (M : ExteriorCoordinates n) (k : Freq n) (u : Hilb n) : Hilb n :=
  M.identify (extPi k (M.identify.symm u))

lemma coefficientPi_zero_mode (M : ExteriorCoordinates n) (u : Hilb n) :
    coefficientPi M (0 : Freq n) u=0 := by
  simp [coefficientPi,extPi_zero_mode]

lemma coefficientPi_even (M : ExteriorCoordinates n) (k : Freq n) (u : Hilb n) :
    coefficientPi M (-k) u=coefficientPi M k u := by
  simp [coefficientPi,extPi_even]

lemma coefficientPi_neg (M : ExteriorCoordinates n) (k : Freq n) (u : Hilb n) :
    coefficientPi M k (-u)= -coefficientPi M k u := by
  simp [coefficientPi,extPi_neg_input]

private lemma coefficientPi_image (M : ExteriorCoordinates n) (k : Freq n) (u : Hilb n) :
    C k (M.identify.symm (coefficientPi M k u))=0 := by
  simp [coefficientPi,extPi_coclosed]

lemma coefficient_orthogonal (M : ExteriorCoordinates n) (k : Freq n) (u v : Hilb n)
    (h0 : k=0 → v=0) (hc : C k (M.identify.symm v)=0) :
    ⟪u - coefficientPi M k u,v⟫_ℝ=0 := by
  by_cases hk : k=0
  · rw [h0 hk,inner_zero_right]
  · have hh := congrArg M.identify (complement_exact k hk (M.identify.symm u))
    have hcomp : u - coefficientPi M k u =
        (q k)⁻¹ • M.identify (W k (C k (M.identify.symm u))) := by
      simpa only [coefficientPi,map_sub,map_smul,LinearEquiv.apply_symm_apply] using hh
    have hpair : ⟪M.identify (W k (C k (M.identify.symm u))), v⟫_ℝ=0 := by
      simpa only [LinearEquiv.apply_symm_apply,hc,map_zero,inner_zero_right] using
        M.adjoint k (C k (M.identify.symm u)) (M.identify.symm v)
    rw [hcomp,real_inner_smul_left,hpair,mul_zero]

lemma coefficient_norm_le (M : ExteriorCoordinates n) (k : Freq n) (u : Hilb n) :
    ‖coefficientPi M k u‖ ≤ ‖u‖ := by
  have hz : k=0 → coefficientPi M k u=0 := by
    intro hk
    subst k
    exact coefficientPi_zero_mode M u
  have hh := norm_add_sq_eq_norm_sq_add_norm_sq_real
    (coefficient_orthogonal M k u (coefficientPi M k u) hz (coefficientPi_image M k u))
  rw [sub_add_cancel] at hh
  have hs := mul_self_nonneg ‖u-coefficientPi M k u‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  nlinarith only [hh,hs]

abbrev Profiles (n : ℕ) := lp (fun _ : Freq n => Hilb n) 2

private lemma projected_summable (M : ExteriorCoordinates n) (f : Profiles n) :
    Memℓp (fun k => coefficientPi M k (f k)) 2 := by
  apply memℓp_gen
  refine Summable.of_nonneg_of_le
    (fun k => Real.rpow_nonneg (norm_nonneg _) _)
    (fun k => Real.rpow_le_rpow (norm_nonneg _) (coefficient_norm_le M k (f k)) (by positivity))
    ?_
  exact (lp.memℓp f).summable (by norm_num)

/-- The actual all-frequency Fourier sequence projection, not a finite
approximation. -/
def projection (M : ExteriorCoordinates n) (f : Profiles n) : Profiles n :=
  ⟨fun k => coefficientPi M k (f k), projected_summable M f⟩

@[simp] lemma projection_apply (M : ExteriorCoordinates n) (f : Profiles n) (k : Freq n) :
    projection M f k=coefficientPi M k (f k) := rfl

def InGauge (M : ExteriorCoordinates n) (f : Profiles n) : Prop :=
  f 0=0 ∧ ∀ k, C k (M.identify.symm (f k))=0

lemma projection_in_gauge (M : ExteriorCoordinates n) (f : Profiles n) : InGauge M (projection M f) :=
  ⟨coefficientPi_zero_mode M (f 0), fun k => coefficientPi_image M k (f k)⟩

lemma projection_fixes_gauge (M : ExteriorCoordinates n) (f : Profiles n) (hf : InGauge M f) :
    projection M f=f := by
  apply lp.ext
  funext k
  change coefficientPi M k (f k)=f k
  by_cases hk : k=0
  · subst k
    rw [coefficientPi_zero_mode,hf.1]
  · unfold coefficientPi
    rw [extPi_fixes k hk _ (hf.2 k),LinearEquiv.apply_symm_apply]

/-- Orthogonality against every coclosed, zero-mean profile in the full
Hilbert space. This is the two-sided perturbation proof's pairing
interface at the sequence-space level. -/
theorem projection_orthogonal (M : ExteriorCoordinates n) (f h : Profiles n) (hh : InGauge M h) :
    ⟪f-projection M f,h⟫_ℝ=0 := by
  rw [lp.inner_eq_tsum]
  simp only [lp.coeFn_sub,Pi.sub_apply,projection_apply]
  have H : (fun k => ⟪f k-coefficientPi M k (f k),h k⟫_ℝ) = fun _ => 0 := by
    funext k
    exact coefficient_orthogonal M k (f k) (h k)
      (fun hk => by simpa [hk] using hh.1) (hh.2 k)
  rw [H,tsum_zero]

/-- In particular the unbounded first-order Fourier seminorm f ↦
Σ (1+|ξ|²) ‖f̂ ξ‖² remains finite. The stronger arbitrary positive or
signed scalar weight statement is proved. -/
theorem projection_preserves_weights (M : ExteriorCoordinates n) (f : Profiles n)
    (w : Freq n→ℝ) (h : Memℓp (fun k => w k • f k) 2) :
    Memℓp (fun k => w k • projection M f k) 2 := by
  apply memℓp_gen
  refine Summable.of_nonneg_of_le
    (fun k => Real.rpow_nonneg (norm_nonneg _) _)
    (fun k => Real.rpow_le_rpow (norm_nonneg _) ?_ (by positivity))
    (h.summable (by norm_num))
  rw [norm_smul,norm_smul,projection_apply]
  exact mul_le_mul_of_nonneg_left (coefficient_norm_le M k (f k)) (norm_nonneg _)

/-- The real and imaginary parts of a real periodic coefficient profile
have even/odd symmetry; the exterior projection preserves it. -/
def RealFourierPair (f g : Profiles n) : Prop := ∀ k, f (-k)=f k ∧ g (-k)= -g k

theorem projection_preserves_reality (M : ExteriorCoordinates n) (f g : Profiles n)
    (h : RealFourierPair f g) : RealFourierPair (projection M f) (projection M g) := by
  intro k
  rcases h k with ⟨hf,hg⟩
  constructor
  · simp only [projection_apply,hf,coefficientPi_even]
  · simp only [projection_apply,hg,coefficientPi_even,coefficientPi_neg]

theorem projection_preserves_d_coeff (M : ExteriorCoordinates n) (f : Profiles n)
    (k : Freq n) : W k (M.identify.symm (projection M f k)) = W k (M.identify.symm (f k)) := by
  simpa only [projection_apply,coefficientPi,LinearEquiv.symm_apply_apply] using
    extPi_preserves_exterior_derivative k (M.identify.symm (f k))

/-- The literal derivative for real/imaginary Fourier profiles; multiplication
by 2π i exchanges the two profiles with the indicated sign. -/
def exteriorDRealPair (M : ExteriorCoordinates n) (f g : Profiles n) (k : Freq n) :
    Forms n × Forms n :=
  ((-(2*Real.pi)) • W k (M.identify.symm (g k)), (2*Real.pi) • W k (M.identify.symm (f k)))

theorem projection_preserves_full_periodic_d_coeff (M : ExteriorCoordinates n)
    (f g : Profiles n) (k : Freq n) :
    exteriorDRealPair M (projection M f) (projection M g) k=exteriorDRealPair M f g k := by
  simp only [exteriorDRealPair,projection_preserves_d_coeff]

/-- This bundles the actual all-frequency orthogonal projection property,
not just its symbol. -/
theorem periodic_coclosed_projection (M : ExteriorCoordinates n) (f : Profiles n) :
    InGauge M (projection M f) ∧ projection M (projection M f)=projection M f ∧
      (∀ h, InGauge M h → ⟪f-projection M f,h⟫_ℝ=0) ∧
      (∀ k, W k (M.identify.symm (projection M f k))=W k (M.identify.symm (f k))) :=
  ⟨projection_in_gauge M f,projection_fixes_gauge M _ (projection_in_gauge M f),
    projection_orthogonal M f,projection_preserves_d_coeff M f⟩


def SpectralH1 (f : Profiles n) : Prop :=
  Memℓp (fun k => Real.sqrt (1+q k) • f k) 2

theorem projection_preserves_spectral_H1 (M : ExteriorCoordinates n) (f : Profiles n)
    (h : SpectralH1 f) : SpectralH1 (projection M f) :=
  projection_preserves_weights M f _ h

theorem projection_nonexpansive_at_origin (M : ExteriorCoordinates n) (f : Profiles n) :
    ‖projection M f‖ ≤ ‖f‖ := by
  have hh := norm_add_sq_eq_norm_sq_add_norm_sq_real
    (projection_orthogonal M f (projection M f) (projection_in_gauge M f))
  rw [sub_add_cancel] at hh
  have hs := mul_self_nonneg ‖f-projection M f‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  nlinarith only [hh,hs]

theorem projection_sub (M : ExteriorCoordinates n) (f g : Profiles n) :
    projection M (f-g)=projection M f-projection M g := by
  apply lp.ext
  funext k
  simp only [lp.coeFn_sub,Pi.sub_apply,projection_apply,coefficientPi,map_sub,extPi_sub]

theorem projection_nonexpansive (M : ExteriorCoordinates n) (f g : Profiles n) :
    ‖projection M f-projection M g‖ ≤ ‖f-g‖ := by
  rw [← projection_sub]
  exact projection_nonexpansive_at_origin M (f-g)

private def scalarComponent (f : Profiles n) (l : Hilb n →L[ℝ] ℝ) : lp (fun _ : Freq n => ℂ) 2 :=
  ⟨fun k => ((l (f k):ℝ):ℂ), by
    apply memℓp_gen
    have hscaled := (lp.memℓp f).const_smul ‖l‖
    refine Summable.of_nonneg_of_le
      (fun k => Real.rpow_nonneg (norm_nonneg _) _)
      (fun k => Real.rpow_le_rpow (norm_nonneg _) ?_ (by positivity))
      (hscaled.summable (by norm_num))
    simpa [Complex.norm_real,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (norm_nonneg l)] using
      l.le_opNorm (f k)⟩

/-- Synthesis in Mathlib's actual multivariate unit-torus Fourier basis,
for each continuous scalar coordinate of a real/imaginary pair. -/
def torusComponent (f g : Profiles n) (l : Hilb n →L[ℝ] ℝ) :=
  (UnitAddTorus.mFourierBasis (d := Fin n)).repr.symm
    (scalarComponent f l + Complex.I • scalarComponent g l)

theorem torusComponent_actual_fourier (f g : Profiles n) (l : Hilb n →L[ℝ] ℝ) (k : Freq n) :
    UnitAddTorus.mFourierCoeff (torusComponent f g l) k =
      ((l (f k):ℝ):ℂ) + Complex.I * ((l (g k):ℝ):ℂ) := by
  rw [← UnitAddTorus.mFourierBasis_repr]
  simp [torusComponent,scalarComponent,lp.coeFn_add,lp.coeFn_smul,smul_eq_mul]

#print axioms PeriodicExteriorGauge.cartan_mode
#print axioms PeriodicExteriorGauge.periodic_coclosed_projection
#print axioms PeriodicExteriorGauge.projection_preserves_spectral_H1
#print axioms PeriodicExteriorGauge.torusComponent_actual_fourier
#print axioms PeriodicExteriorGauge.projection_preserves_reality
#print axioms PeriodicExteriorGauge.projection_preserves_full_periodic_d_coeff
end PeriodicExteriorGauge
