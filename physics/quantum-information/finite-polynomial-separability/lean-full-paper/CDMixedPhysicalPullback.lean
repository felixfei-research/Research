import CDMixedFiveWitness

open Polynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 300000
namespace CDBipartite

local instance cdPR1 : CommRing ℝ[X] := Polynomial.commRing
local instance cdPR2 : CommRing ℝ[X][X] := Polynomial.commRing
local instance cdPR3 : CommRing ℝ[X][X][X] := Polynomial.commRing
local instance : CommRing SlopePoly := Polynomial.commRing
local instance : CommRing MixedSlopePoly := Polynomial.commRing

def mixConst (r : ℝ) : MixedSlopePoly := C (kConst r)
def affineMomentParam {I : Type*} (L : V25 →ₗ[ℝ] (I→ℝ))
    (c : I→ℝ) (J : V25) (i : I) : SlopePoly :=
  kConst (c i) + ∑ j : Fin 25, kConst (L (Pi.single j 1) i) * liftParameter J j

def mixedAffineParam {I : Type*} (L : V25 →ₗ[ℝ] (I→ℝ))
    (c R : I→ℝ) (J : V25) (i : I) : MixedSlopePoly :=
  (1-X) * C (affineMomentParam L c J i) + X * mixConst (R i)

theorem eval_affineMomentParam {I : Type*} (L : V25 →ₗ[ℝ] (I→ℝ)) (c : I→ℝ)
    (J : V25) (i : I) (t s e y : ℝ) :
    evalAll t s e y (affineMomentParam L c J i) = (c + L (ell J t s e y)) i := by
  classical
  have hc (r : ℝ) : evalAll t s e y (kConst r)=r := by simp [evalAll,kConst]
  simp only [affineMomentParam,map_add,map_sum,map_mul,hc,evalLift,Pi.add_apply]
  congr 1
  have hv : ell J t s e y = ∑ j : Fin 25, ell J t s e y j • (Pi.single j (1:ℝ) : V25) := by
    ext k; simp [Pi.single_apply]
  conv_rhs => rw [hv,map_sum]
  simp [map_smul,mul_comm]

theorem eval_mixedAffineParam {I : Type*} (L : V25 →ₗ[ℝ] (I→ℝ)) (c R : I→ℝ)
    (J : V25) (i : I) (t s e y z : ℝ) :
    mixEval t s e y z (mixedAffineParam L c R J i) =
      ((1-z) • (c + L (ell J t s e y)) + z • R) i := by
  have hC (q : SlopePoly) : mixEval t s e y z (C q)= evalAll t s e y q := by simp [mixEval]
  have hc (r : ℝ) : evalAll t s e y (kConst r)=r := by simp [evalAll,kConst]
  have hX : mixEval t s e y z X=z := by simp [mixEval]
  simp only [mixedAffineParam,map_add,map_mul,map_sub,map_one,hX,hC,mixConst,hc,eval_affineMomentParam,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

def mixedAffinePull {I : Type*} (L : V25 →ₗ[ℝ] (I→ℝ)) (c R : I→ℝ)
    (J : V25) (p : MvPolynomial I ℝ) : MixedSlopePoly :=
  MvPolynomial.eval₂ (C.comp (C.comp (C.comp (C.comp C)))) (mixedAffineParam L c R J) p

theorem eval_mixedAffinePull {I : Type*} (L : V25 →ₗ[ℝ] (I→ℝ)) (c R : I→ℝ)
    (J : V25) (p : MvPolynomial I ℝ) (t s e y z : ℝ) :
    mixEval t s e y z (mixedAffinePull L c R J p) =
      MvPolynomial.eval ((1-z) • (c + L (ell J t s e y)) + z • R) p := by
  unfold mixedAffinePull
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · ext r; simp [mixEval,evalAll,kConst]
  · funext i; exact eval_mixedAffineParam L c R J i t s e y z

theorem mixedAffinePull_nonzero {I : Type*} (L : V25 →ₗ[ℝ] (I→ℝ)) (c R : I→ℝ)
    (J : V25) (p : MvPolynomial I ℝ) (hp : MvPolynomial.eval R p≠0) :
    mixedAffinePull L c R J p≠0 := by
  intro h
  have hE := eval_mixedAffinePull L c R J p 0 0 0 0 1
  rw [h,map_zero] at hE
  apply hp
  simpa using hE.symm

#print axioms eval_mixedAffinePull
#print axioms mixedAffinePull_nonzero
end CDBipartite
