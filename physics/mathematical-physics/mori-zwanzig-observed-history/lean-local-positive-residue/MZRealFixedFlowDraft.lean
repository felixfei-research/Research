import MZBernsteinComplexFlowDraft
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Module

open Set
open scoped BigOperators ComplexConjugate

namespace MZResidue.FiniteAuxiliary
set_option maxHeartbeats 900000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]

def fixedReal (J : V →L[ℝ] V) : Submodule ℝ V where
  carrier := {v | J v=v}
  zero_mem' := map_zero J
  add_mem' := by intro a b ha hb; change J (a+b)=a+b; rw [map_add,ha,hb]
  smul_mem' := by intro a v hv; change J (a • v)=a • v; rw [map_smul,hv]

private theorem fixed_def (J : V →L[ℝ] V) (u : fixedReal J) : J u=u := u.property

noncomputable def fixedRealPart (J : V →L[ℝ] V) (hJ : ∀ a : ℂ,∀ v,J (a • v)=star a • J v)
    (hi : Function.Involutive J) (v : V) : fixedReal J :=
  ⟨((1/2:ℂ)) • (v+J v),by
    change J ((1/2:ℂ) • (v+J v))=(1/2:ℂ) • (v+J v)
    rw [hJ,map_add,hi v,add_comm (J v)]
    simp⟩

noncomputable def fixedImagPart (J : V →L[ℝ] V) (hJ : ∀ a : ℂ,∀ v,J (a • v)=star a • J v)
    (hi : Function.Involutive J) (v : V) : fixedReal J :=
  ⟨(-Complex.I/2:ℂ) • (v-J v),by
    change J ((-Complex.I/2:ℂ) • (v-J v))=(-Complex.I/2:ℂ) • (v-J v)
    rw [hJ,map_sub,hi v]
    simp only [star_div₀,star_neg,Complex.star_def,Complex.conj_I,map_ofNat,neg_neg]
    rw [show J v-v= -(v-J v) by abel,smul_neg,←neg_smul,neg_div]⟩

private noncomputable def reconstruct (J : V →L[ℝ] V) :
    (fixedReal J × fixedReal J) →ₗ[ℝ] V where
  toFun u := (u.1:V)+Complex.I • (u.2:V)
  map_add' := by
    intro u v
    change (u.1:V)+(v.1:V)+Complex.I • ((u.2:V)+(v.2:V)) =
      ((u.1:V)+Complex.I • (u.2:V))+((v.1:V)+Complex.I • (v.2:V))
    rw [smul_add]
    abel
  map_smul' := by
    intro c u
    change c • (u.1:V)+Complex.I • (c • (u.2:V)) = c • ((u.1:V)+Complex.I • (u.2:V))
    rw [smul_add,smul_comm Complex.I c]

private theorem reconstruct_parts (J : V →L[ℝ] V) (hJ) (hi) (v : V) :
    reconstruct J (fixedRealPart J hJ hi v,fixedImagPart J hJ hi v)=v := by
  change (1/2:ℂ) • (v+J v)+Complex.I • ((-Complex.I/2:ℂ) • (v-J v))=v
  rw [smul_smul,show Complex.I*(-Complex.I/2)=(1/2:ℂ) by
    calc
      _ = -(Complex.I*Complex.I)/2 := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring,
    ←smul_add,show (v+J v)+(v-J v)=(2:ℂ) • v by rw [two_smul]; abel,
    smul_smul]
  norm_num

private theorem parts_reconstruct (J : V →L[ℝ] V) (hJ) (hi) (u : fixedReal J × fixedReal J) :
    (fixedRealPart J hJ hi (reconstruct J u),fixedImagPart J hJ hi (reconstruct J u))=u := by
  have he : J (reconstruct J u)=(u.1:V)-Complex.I • (u.2:V) := by
    change J ((u.1:V)+Complex.I • (u.2:V))=_
    rw [map_add,hJ,fixed_def,fixed_def,Complex.star_def,Complex.conj_I,neg_smul,sub_eq_add_neg]
  apply Prod.ext <;> apply Subtype.ext
  · change (1/2:ℂ) • (reconstruct J u+J (reconstruct J u))=(u.1:V)
    rw [he,show reconstruct J u=(u.1:V)+Complex.I • (u.2:V) by rfl,
      show (u.1:V)+Complex.I • (u.2:V)+((u.1:V)-Complex.I • (u.2:V))=(2:ℂ) • (u.1:V)
        by rw [two_smul]; abel,smul_smul]
    norm_num
  · change (-Complex.I/2:ℂ) • (reconstruct J u-J (reconstruct J u))=(u.2:V)
    rw [he,show reconstruct J u=(u.1:V)+Complex.I • (u.2:V) by rfl,
      show (u.1:V)+Complex.I • (u.2:V)-((u.1:V)-Complex.I • (u.2:V))=
        (2:ℂ) • (Complex.I • (u.2:V)) by rw [two_smul]; abel,smul_smul,smul_smul,
      show (-Complex.I/2:ℂ)*2*Complex.I=1 by
        calc
          _ = -(Complex.I*Complex.I) := by ring
          _ = _ := by rw [Complex.I_mul_I,neg_neg],
      one_smul]

noncomputable def realFormEquiv (J : V →L[ℝ] V)
    (hJ : ∀ a : ℂ,∀ v,J (a • v)=star a • J v) (hi : Function.Involutive J) :
    (fixedReal J × fixedReal J) ≃ₗ[ℝ] V :=
  { reconstruct J with
      invFun := fun v => (fixedRealPart J hJ hi v,fixedImagPart J hJ hi v)
      left_inv := parts_reconstruct J hJ hi
      right_inv := reconstruct_parts J hJ hi }

theorem fixed_real_dimension [FiniteDimensional ℂ V]
    (J : V →L[ℝ] V) (hJ : ∀ a : ℂ,∀ v,J (a • v)=star a • J v)
    (hi : Function.Involutive J) :
    Module.finrank ℝ (fixedReal J)=Module.finrank ℂ V := by
  letI : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  have h := LinearEquiv.finrank_eq (realFormEquiv J hJ hi)
  rw [Module.finrank_prod,←Module.finrank_mul_finrank ℝ ℂ V,Complex.finrank_real_complex] at h
  omega

variable [CompleteSpace V] [FiniteDimensional ℂ V]

noncomputable def restrictRealFlowGenerator (J A : V →L[ℝ] V)
    (hAJ : ∀ v,J (A v)=A (J v)) : fixedReal J →L[ℝ] fixedReal J :=
  (A.comp (fixedReal J).subtypeL).codRestrict (fixedReal J)
    (fun v => by change J (A v)=A v; rw [hAJ,fixed_def])

/-- The real autonomous implementation has exactly the same trajectory, not
only the same algebraic state-count, on the conjugation-fixed states. -/
theorem restricted_real_flow (J A : V →L[ℝ] V)
    (hAJ : ∀ v,J (A v)=A (J v)) (v : fixedReal J) (t : ℝ) (ht : 0≤t) :
    (flow (restrictRealFlowGenerator J A hAJ) t v : V)=flow A t v := by
  letI : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  let B := restrictRealFlowGenerator J A hAJ
  let X : ℝ→V := fun s => (flow B s v : V)
  have hX (s : ℝ) : HasDerivAt X (A (X s)) s := by
    let L := (fixedReal J).subtypeL
    have hh := (flow_derivative B s).clm_apply (hasDerivAt_const s v)
    have hd := L.hasFDerivAt.comp_hasDerivAt s hh
    simpa only [ContinuousLinearMap.mul_apply,map_zero,add_zero] using hd
  have hh := duhamel A X (fun _ => 0) t ht (fun s _ => by simpa using hX s) continuousOn_const
  simpa [X,flow_zero] using hh

#print axioms fixed_real_dimension
#print axioms restricted_real_flow

end MZResidue.FiniteAuxiliary
