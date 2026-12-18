import MZBernsteinDuhamelDraft
import MZBernsteinTailDraft
import Mathlib.Analysis.Calculus.Deriv.Prod

open Set MeasureTheory
open scoped Interval BigOperators Topology unitInterval

namespace MZResidue.Bernstein
set_option maxHeartbeats 1200000

open FiniteAuxiliary

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private noncomputable def coord (n : ℕ) (j : Fin (n+1)) : (Fin (n+1) → V) →L[ℝ] V :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => V) j

@[simp] theorem coord_apply (n : ℕ) (j : Fin (n+1)) (v : Fin (n+1) → V) :
    coord n j v = v j := rfl

noncomputable def chainGenerator (β : ℝ) (n : ℕ) :
    (Fin (n+1) → V) →L[ℝ] (Fin (n+1) → V) :=
  ContinuousLinearMap.pi fun j =>
    (β*((j.val:ℝ)+1)) • ((if h : j.val<n then coord n ⟨j.val+1,by omega⟩ else 0)-coord n j)

noncomputable def chainInput (n : ℕ) : V →L[ℝ] (Fin (n+1) → V) :=
  ContinuousLinearMap.pi fun j =>
    if j.val=n then ContinuousLinearMap.id ℝ V else 0

noncomputable def chainOutput (n : ℕ) (T : ℝ → V →L[ℝ] V) :
    (Fin (n+1) → V) →L[ℝ] V :=
  ∑ j : Fin (n+1), (T (bernstein.z j)).comp (coord n j)

noncomputable def impulseVector (β : ℝ) (n : ℕ) (v : V) (t : ℝ) :
    Fin (n+1) → V := fun j => impulse β n j t • v

theorem impulse_vector_derivative (β : ℝ) (n : ℕ) (v : V) (t : ℝ) :
    HasDerivAt (impulseVector β n v) (chainGenerator β n (impulseVector β n v t)) t := by
  rw [hasDerivAt_pi]
  intro j
  by_cases hj : j.val<n
  · have h := (impulse_step_hasDerivAt β n j.val hj t).smul_const v
    convert h using 1
    simp [chainGenerator,coord,hj,impulseVector,smul_sub,smul_smul,mul_sub,sub_smul]
  · have hj' : j.val=n := by have := j.isLt; omega
    have h := (impulse_final_hasDerivAt β n t).smul_const v
    have hfun : (fun s => impulseVector β n v s j) = fun s => impulse β n n s • v := by
      funext s
      dsimp only [impulseVector]
      rw [hj']
    rw [hfun]
    convert h using 1
    simp [chainGenerator,coord,hj,hj',impulseVector,smul_neg,smul_smul,neg_smul,mul_assoc]

theorem impulse_vector_zero (β : ℝ) (n : ℕ) (v : V) :
    impulseVector β n v 0 = chainInput n v := by
  ext j
  unfold impulseVector chainInput
  rw [impulse_zero β n j.val (by have := j.isLt; omega)]
  by_cases h : j.val=n <;> simp [h]

theorem actual_chain_homogeneous_flow (β : ℝ) (n : ℕ) (v : V) (t : ℝ) (ht : 0≤t) :
    flow (chainGenerator β n) t (chainInput n v) = impulseVector β n v t := by
  have h := duhamel (chainGenerator β n) (impulseVector β n v) (fun _ => 0) t ht
    (fun s _ => by simpa using impulse_vector_derivative β n v s) continuousOn_const
  simpa [impulse_vector_zero] using h.symm

theorem actual_chain_output_impulse (β : ℝ) (n : ℕ) (T : ℝ → V →L[ℝ] V) (v : V) (t : ℝ) :
    chainOutput n T (impulseVector β n v t)=reducedKernel β n T t v := by
  simp only [chainOutput,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
    coord,ContinuousLinearMap.proj_apply,impulseVector,reducedKernel,ContinuousLinearMap.smul_apply,map_smul]

/-- Exact scalar-coordinate finite ODE representation of the same Bernstein kernel
that occurs in the (M.16) estimate, for arbitrary continuous forcing. -/
theorem actual_chain_forced_output (β : ℝ) (n : ℕ) (T : ℝ → V →L[ℝ] V) (X : ℝ → V)
    (hX : Continuous X) :
    ∃ Z : ℝ → Fin (n+1) → V, Z 0=0 ∧
      (∀ t,HasDerivAt Z (chainGenerator β n (Z t)+chainInput n (X t)) t) ∧
      ∀ t≥0, chainOutput n T (Z t) = ∫ s in 0..t,reducedKernel β n T (t-s) (X s) := by
  let F := fun s => chainInput n (X s)
  let A : (Fin (n+1) → V) →L[ℝ] (Fin (n+1) → V) := chainGenerator β n
  let Z := forced A F 0
  have hF : Continuous F := (chainInput n).continuous.comp hX
  have hD (t : ℝ) := forced_solves A F hF 0 t
  refine ⟨Z,forced_zero A F 0,hD,?_⟩
  intro t ht
  have hz := duhamel A Z F t ht (fun s _ => hD s) hF.continuousOn
  have hI : IntervalIntegrable (fun s => flow A (t-s) (F s)) volume 0 t :=
    (((flow_continuous A).comp (continuous_const.sub continuous_id)).clm_apply hF).intervalIntegrable 0 t
  have hC := (chainOutput n T).intervalIntegral_comp_comm hI
  have hz₀ : Z 0=0 := forced_zero A F 0
  rw [hz,hz₀,map_zero,zero_add,←hC]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  change chainOutput n T (flow (chainGenerator β n) (t-s) (chainInput n (X s))) = _
  rw [actual_chain_homogeneous_flow β n (X s) (t-s) (sub_nonneg.mpr hs.2),
    actual_chain_output_impulse]

#print axioms actual_chain_forced_output
end MZResidue.Bernstein
