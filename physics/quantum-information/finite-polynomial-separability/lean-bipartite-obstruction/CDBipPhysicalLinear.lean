import CDBipFoldingMatrix
import CDBipFeatureSpan
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order

open Complex
open scoped BigOperators ComplexOrder
noncomputable section
namespace CDBipartite

def pairM (a : C25) : V25→ₗ[ℝ] ℂ where
  toFun := pairC a
  map_add' := by simp [pairC, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r m
    simp only [pairC,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Complex.ofReal_mul,
      Complex.real_smul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def massLin : V25→ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℂ where
  toFun := massMatrix
  map_add' := by intro a b; ext i j; exact map_add (pairM (entryCoeff i j)) a b
  map_smul' := by intro a b; ext i j; exact map_smul (pairM (entryCoeff i j)) a b

def physLin {r s : ℕ} (h : r+s=4) :
    V25→ₗ[ℝ] Matrix (Fin (r+1)×Fin (s+1)) (Fin (r+1)×Fin (s+1)) ℂ where
  toFun := physMatrix h
  map_add' := by
    intro a b
    ext i j
    change _ * pairC _ (a+b)= _*pairC _ a+_*pairC _ b
    rw [show ∀ a b c, pairC c (a+b)=pairC c a+pairC c b by intro a b c; exact map_add (pairM c) a b,mul_add]
  map_smul' := by
    intro r a
    ext i j
    change _ * pairC _ (r • a)= r • (_*pairC _ a)
    rw [show ∀ r a c, pairC c (r • a)=r • pairC c a by intro r a c; exact map_smul (pairM c) r a]
    simp [Complex.real_smul,mul_left_comm]

def conjTran {ι : Type*} : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ where
  toFun A := A.conjTranspose
  map_add' := by intros; simp
  map_smul' := by intro r A; ext i j; simp [Matrix.conjTranspose_apply,Complex.real_smul]

theorem outer_hermitian {I : Type*} (w : I→ℂ) : Matrix.IsHermitian (outer w : Matrix I I ℂ) := by
  ext i j
  simp [Matrix.conjTranspose_apply,outer,star_mul,mul_comm]

theorem mass_eval (p : ℝ×ℝ×ℝ) (hp : p∈omega) :
    massMatrix (featXYZ p) = outer (fun i : Fin 5=>
      binomialPower (spinA p.2.2) (spinB p.1 p.2.1 p.2.2) i.val) := by
  ext i j
  exact entryCoeff_eval p.1 p.2.1 p.2.2 hp i j

theorem mass_hermitian (m : V25) : (massMatrix m).IsHermitian := by
  have h := feat_ext (conjTran.comp massLin) massLin (fun p hp=>by
    change (massMatrix (featXYZ p)).conjTranspose=massMatrix (featXYZ p)
    rw [mass_eval p hp]
    exact outer_hermitian _)
  exact DFunLike.congr_fun h m

theorem phys_hermitian {r s : ℕ} (h : r+s=4) (m : V25) : (physMatrix h m).IsHermitian := by
  have hMap := feat_ext (conjTran.comp (physLin h)) (physLin h) (fun p hp=>by
    change (physMatrix h (featXYZ p)).conjTranspose=physMatrix h (featXYZ p)
    have hPure := funext fun i=>funext fun j=>pure_eval r s h p.1 p.2.1 p.2.2 hp i j
    change physMatrix h (featXYZ p) = _ at hPure
    rw [hPure]
    exact outer_hermitian _)
  exact DFunLike.congr_fun hMap m

theorem pure_norm (r s : ℕ) (p : ℝ×ℝ×ℝ) (hp : p∈omega) :
    ∑ ij : Fin (r+1)×Fin (s+1),
       normSq (symVec r (spinA p.2.2) (spinB p.1 p.2.1 p.2.2) ij.1 *
        symVec s (spinA p.2.2) (spinB p.1 p.2.1 p.2.2) ij.2) = 1 := by
  have hb := bloch_spinor p.1 p.2.1 p.2.2 hp
  rw [Fintype.sum_prod_type]
  simp_rw [map_mul,←Finset.mul_sum,symVec_norm,hb.1,hb.2.1,bloch_diag_add,one_pow,mul_one]
  rw [symVec_norm,hb.1,hb.2.1,bloch_diag_add,one_pow]

theorem phys_trace {r s : ℕ} (h : r+s=4) (m : V25) :
    (physMatrix h m).trace=(m 0:ℂ) := by
  let tr : Matrix (Fin (r+1)×Fin (s+1)) (Fin (r+1)×Fin (s+1)) ℂ →ₗ[ℝ] ℂ :=
    Matrix.traceLinearMap (Fin (r+1)×Fin (s+1)) ℝ ℂ
  let m0 : V25→ₗ[ℝ] ℂ := (Complex.ofRealLI.toLinearMap).comp massCLM.toLinearMap
  have hMap := feat_ext (tr.comp (physLin h)) m0 (fun p hp=>by
    change (∑ i, physMatrix h (featXYZ p) i i)=((featXYZ p 0:ℝ):ℂ)
    have h0 : featXYZ p 0=1 := rfl
    rw [h0]
    have hE (i : Fin (r+1)×Fin (s+1)) : physMatrix h (featXYZ p) i i =
      (normSq (symVec r (spinA p.2.2) (spinB p.1 p.2.1 p.2.2) i.1 *
        symVec s (spinA p.2.2) (spinB p.1 p.2.1 p.2.2) i.2):ℂ) := by
      rw [featXYZ,pure_eval r s h p.1 p.2.1 p.2.2 hp]
      exact Complex.mul_conj _
    simp_rw [hE]
    exact_mod_cast pure_norm r s p hp)
  exact DFunLike.congr_fun hMap m

#print axioms phys_hermitian
#print axioms phys_trace
end CDBipartite
