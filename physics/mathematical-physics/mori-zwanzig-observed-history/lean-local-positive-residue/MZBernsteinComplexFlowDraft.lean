import MZBernsteinModelDraft
import Mathlib.Analysis.Normed.Group.FunctionSeries

open Set MeasureTheory
open scoped BigOperators

namespace MZResidue.FiniteAuxiliary
set_option maxHeartbeats 1200000

variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem flow_norm_le [Nontrivial V] (A : V →L[ℝ] V) (t : ℝ) (ht : 0≤t) :
    ‖flow A t‖≤Real.exp (‖A‖*t) := by
  let X := t • A
  have hX : ‖X‖=‖A‖*t := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,mul_comm]
  change ‖NormedSpace.exp ℝ X‖ ≤ _
  rw [←hX,Real.exp_eq_exp_ℝ, ←(NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X).tsum_eq,
    ←(NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖).tsum_eq]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X)).trans ?_
  refine Summable.tsum_le_tsum (fun k => ?_) (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X)
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖).summable
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(Nat.factorial k : ℝ)⁻¹),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le X k) (by positivity)

variable [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
variable [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]

/-- Make an actual complex linear map from a real linear map and its proved
compatibility with multiplication by complex scalars. -/
noncomputable def liftComplex (F : V →L[ℝ] W) (hF : ∀ a : ℂ,∀ v,F (a • v)=a • F v) :
    V →L[ℂ] W := {
  toLinearMap := { toFun := F, map_add' := F.map_add, map_smul' := hF }
  cont := F.continuous
}

theorem flow_preserves_complex (A : V →L[ℝ] V)
    (hA : ∀ a : ℂ,∀ v,A (a • v)=a • A v) (t : ℝ) (a : ℂ) (v : V) :
    flow A t (a • v)=a • flow A t v := by
  let J : V →L[ℝ] V := (a • ContinuousLinearMap.id ℂ V).restrictScalars ℝ
  have hJ (x : V) : J x=a • x := rfl
  have hc : Commute A J := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.mul_apply,hJ,hA]
  have hd : Commute (t • A) J := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,hJ,hA,smul_comm t a]
  have h := hd.exp_left ℝ
  have hh := congrArg (fun F : V→L[ℝ] V => F v) h.eq
  simpa only [ContinuousLinearMap.mul_apply,hJ,flow] using hh

variable {J : Type*} [Fintype J] [FiniteDimensional ℂ V]

noncomputable def modelGenerator (D : V →L[ℂ] V) (R : J → V →L[ℂ] V) (ω : J→ℂ)
    (β : ℝ) (n : ℕ) (T : ℝ → V →L[ℂ] V) : BernsteinState R n →L[ℝ] BernsteinState R n :=
  feedbackGenerator (D.restrictScalars ℝ) (bernsteinHidden R ω β n)
    (bernsteinInput R n) (bernsteinOutput R n T)

theorem model_generator_complex (D : V →L[ℂ] V) (R : J → V →L[ℂ] V) (ω : J→ℂ)
    (β : ℝ) (n : ℕ) (T : ℝ → V →L[ℂ] V) (a : ℂ) (u : BernsteinState R n) :
    modelGenerator D R ω β n T (a • u)=a • modelGenerator D R ω β n T u := by
  rcases u with ⟨x,p,c⟩
  simp only [modelGenerator,feedbackGenerator,bernsteinHidden,parallelGenerator,bernsteinInput,
    bernsteinOutput,ContinuousLinearMap.prod_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst,
    ContinuousLinearMap.coe_snd,Prod.smul_mk,ContinuousLinearMap.coe_restrictScalars',map_smul]
  congr 1
  · change D (a • x) - (poleOutput R (a • p)+Bernstein.chainOutput n
      (fun s => (T s).restrictScalars ℝ) (a • c)) =
        a • (D x-(poleOutput R p+Bernstein.chainOutput n (fun s => (T s).restrictScalars ℝ) c))
    simp only [poleOutput,Bernstein.chainOutput,ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,map_smul,Pi.smul_apply,
      ContinuousLinearMap.proj_apply,Bernstein.coord_apply,smul_sub,smul_add,Finset.smul_sum]
  · apply Prod.ext
    · change poleInput R (a • x)+poleGenerator R ω (a • p) =
        a • (poleInput R x+poleGenerator R ω p)
      simp [poleInput,poleGenerator,smul_add]
    · change Bernstein.chainInput n (a • x)+Bernstein.chainGenerator β n (a • c) =
        a • (Bernstein.chainInput n x+Bernstein.chainGenerator β n c)
      funext j
      by_cases hj : j.val<n <;> by_cases he : j.val=n <;>
        simp [Bernstein.chainInput,Bernstein.chainGenerator,Bernstein.coord_apply,hj,he,smul_add,smul_sub,
          smul_comm (β*((j.val:ℝ)+1)) a,smul_comm (β*((n:ℝ)+1)) a]

#print axioms model_generator_complex

end MZResidue.FiniteAuxiliary
