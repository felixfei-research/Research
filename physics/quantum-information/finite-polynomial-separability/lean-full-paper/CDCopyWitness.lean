import CDWitnessBoolean

open Matrix Complex
open scoped BigOperators
noncomputable section
namespace CDBipartite

def copyPower {A : Type*} (k : ℕ) (M : Matrix A A ℂ) :
    Matrix (Fin k→A) (Fin k→A) ℂ :=
  fun i j=>∏ l, M (i l) (j l)

def copyWitnessComplexPoly {A : Type*} [Fintype A] (k : ℕ)
    (W : Matrix (Fin k→A) (Fin k→A) ℂ) : MvPolynomial (MatrixCoord A) ℂ :=
  ∑ i, ∑ j, MvPolynomial.C (W i j) * ∏ l : Fin k, genericMat A (j l) (i l)

def copyWitnessPoly {A : Type*} [Fintype A] (k : ℕ)
    (W : Matrix (Fin k→A) (Fin k→A) ℂ) : MvPolynomial (MatrixCoord A) ℝ :=
  rePoly (copyWitnessComplexPoly k W)

theorem eval_copyWitnessPoly {A : Type*} [Fintype A] (k : ℕ)
    (W : Matrix (Fin k→A) (Fin k→A) ℂ) (M : Matrix A A ℂ) :
    MvPolynomial.eval (coords M) (copyWitnessPoly k W) = (W*copyPower k M).trace.re := by
  classical
  rw [copyWitnessPoly,rePoly_eval]
  have he (i j : A) : MvPolynomial.eval₂ (RingHom.id ℂ) (fun i : MatrixCoord A=>(coords M i:ℂ))
      (genericMat A i j) = M i j := by
    simp [genericMat,coords]
    simpa only [mul_comm] using Complex.re_add_im (M i j)
  let f := MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun i : MatrixCoord A=>(coords M i:ℂ))
  have hC (x : ℂ) : f (MvPolynomial.C x)=x := by simp [f]
  have hE (i j : A) : f (genericMat A i j)=M i j := he i j
  change (f (copyWitnessComplexPoly k W)).re = _
  congr 1
  simp only [copyWitnessComplexPoly,map_sum,map_mul,map_prod,hC,hE,copyPower,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]

theorem copyPower_herm {A : Type*} (k : ℕ) (M : Matrix A A ℂ) (hM : M.IsHermitian) :
    (copyPower k M).IsHermitian := by
  ext i j
  change star (∏ l : Fin k, M (j l) (i l))=∏ l : Fin k, M (i l) (j l)
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro l _
  exact congrArg (fun N : Matrix A A ℂ=>N (i l) (j l)) hM

theorem trace_mul_hermitian_real {A : Type*} [Fintype A]
    (M N : Matrix A A ℂ) (hM : M.IsHermitian) (hN : N.IsHermitian) :
    ((M*N).trace).im=0 := by
  have he : star ((M*N).trace)=(M*N).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,hM.eq,hN.eq,Matrix.trace_mul_comm]
  have h := congrArg Complex.im he
  simp [Complex.star_def] at h
  linarith

theorem copyWitness_real {A : Type*} [Fintype A] (k : ℕ)
    (W : Matrix (Fin k→A) (Fin k→A) ℂ) (hW : W.IsHermitian)
    (M : Matrix A A ℂ) (hM : M.IsHermitian) :
    (MvPolynomial.eval (coords M) (copyWitnessPoly k W):ℂ) = (W*copyPower k M).trace := by
  apply Complex.ext
  · simpa using eval_copyWitnessPoly k W M
  · simp [trace_mul_hermitian_real W _ hW (copyPower_herm k M hM)]

#print axioms eval_copyWitnessPoly
#print axioms copyWitness_real
end CDBipartite
