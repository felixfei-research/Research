import LondonActualGlobalWeakCutoff
import LondonActualGlobalApproxIdentityL2
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace Convolution
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][MeasurableSpace X][BorelSpace X][FiniteDimensional ℝ X]
variable (ν:Measure X)[IsAddHaarMeasure ν]

def londonTruncScale (n:ℕ):ℝ:=((n:ℝ)+1)⁻¹
def londonTruncCutoff (χ:X→ℝ)(n:ℕ)(x:X):ℝ:=χ (londonTruncScale n • x)

lemma london_trunc_scale_bounds (n:ℕ):0<londonTruncScale n ∧ londonTruncScale n≤1:=by
  unfold londonTruncScale
  exact ⟨inv_pos.mpr (by positivity),inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n])⟩

lemma london_trunc_scale_tendsto:Tendsto londonTruncScale atTop (𝓝 0):=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

lemma london_trunc_cutoff_properties (χ:X→ℝ)(hχ:ContDiff ℝ 1 χ)(hχS:HasCompactSupport χ)(n:ℕ):
    ContDiff ℝ 1 (londonTruncCutoff χ n)∧HasCompactSupport (londonTruncCutoff χ n)∧
      (∀x v,fderiv ℝ (londonTruncCutoff χ n) x v=
        londonTruncScale n * fderiv ℝ χ (londonTruncScale n•x) v):=by
  let a:=londonTruncScale n
  let H : X ≃ₜ X := Homeomorph.smulOfNeZero a (london_trunc_scale_bounds n).1.ne'
  have hS:HasCompactSupport (χ∘H):=hχS.comp_homeomorph H
  refine ⟨hχ.comp (contDiff_const.smul contDiff_id),hS,?_⟩
  intro x v
  have h1:HasFDerivAt (fun y:X=>a•y) (a•ContinuousLinearMap.id ℝ X) x:=(a•ContinuousLinearMap.id ℝ X).hasFDerivAt
  have h2:=((hχ.differentiable le_rfl) (a•x)).hasFDerivAt.comp x h1
  change fderiv ℝ (χ ∘ (fun y:X=>a•y)) x v=_
  rw [h2.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]

lemma london_trunc_cutoff_tendsto (χ:X→ℝ)(hχ:Continuous χ)(hχ0:χ 0=1)(x:X):
    Tendsto (fun n=>londonTruncCutoff χ n x) atTop (𝓝 1):=by
  have H:Tendsto (fun n=>londonTruncScale n•x) atTop (𝓝 ((0:ℝ)•x)):=london_trunc_scale_tendsto.smul_const x
  simpa [londonTruncCutoff,hχ0,Function.comp_def] using hχ.continuousAt.tendsto.comp H

def londonTruncWeakSlope (χ f D:X→ℝ)(v:X)(n:ℕ)(x:X):ℝ:=
  londonTruncCutoff χ n x*D x+fderiv ℝ (londonTruncCutoff χ n) x v*f x

/-- Exhaustion by real smooth cutoffs yields convergence both of
the value and of the actual weak derivative. Together with the exact
weak product rule this is the genuine H¹ truncation step. -/
theorem actual_london_global_weak_truncation (v:X)(f D χ:X→ℝ)
    (hf:MemLp f 2 ν)(hD:MemLp D 2 ν)(hW:londonWeakDirectional ν v f D)
    (hχ:ContDiff ℝ 1 χ)(hχS:HasCompactSupport χ)(hχ0:χ 0=1)(hPos:∀x,0≤χ x∧χ x≤1):
    (∀n:ℕ,MemLp (fun x=>londonTruncCutoff χ n x*f x) 2 ν∧
      MemLp (londonTruncWeakSlope χ f D v n) 2 ν ∧
      HasCompactSupport (fun x=>londonTruncCutoff χ n x*f x)∧
      HasCompactSupport (londonTruncWeakSlope χ f D v n)∧
      londonWeakDirectional ν v (fun x=>londonTruncCutoff χ n x*f x) (londonTruncWeakSlope χ f D v n))∧
    Tendsto (fun n:ℕ=>∫x,(londonTruncCutoff χ n x*f x-f x)^2 ∂ν) atTop (𝓝 0) ∧
    Tendsto (fun n:ℕ=>∫x,(londonTruncWeakSlope χ f D v n x-D x)^2 ∂ν) atTop (𝓝 0):=by
  have hP:=fun n:ℕ=>london_trunc_cutoff_properties χ hχ hχS n
  have H:∀n:ℕ,MemLp (fun x=>londonTruncCutoff χ n x*f x) 2 ν∧
      MemLp (londonTruncWeakSlope χ f D v n) 2 ν ∧
      HasCompactSupport (fun x=>londonTruncCutoff χ n x*f x)∧
      HasCompactSupport (londonTruncWeakSlope χ f D v n)∧
      londonWeakDirectional ν v (fun x=>londonTruncCutoff χ n x*f x) (londonTruncWeakSlope χ f D v n):=
    fun n=>actual_london_weak_cutoff_product ν v f D (londonTruncCutoff χ n) hf hD hW (hP n).1 (hP n).2.1
  have hB:∀n:ℕ,∀x:X,0≤londonTruncCutoff χ n x∧londonTruncCutoff χ n x≤1:=
    fun n x=>hPos (londonTruncScale n•x)
  have hT:∀x:X,Tendsto (fun n=>londonTruncCutoff χ n x) atTop (𝓝 1):=
    london_trunc_cutoff_tendsto χ hχ.continuous hχ0
  obtain ⟨C,hC⟩:∃C:ℝ,∀x:X,‖fderiv ℝ χ x v‖≤C:=
    (london_directional_fderiv_compact χ hχ hχS v).2.exists_bound_of_continuous
       (london_directional_fderiv_compact χ hχ hχS v).1
  have hC0:0≤C:=(norm_nonneg (fderiv ℝ χ 0 v)).trans (hC 0)
  have hDerB:∀n:ℕ,∀x:X,|fderiv ℝ (londonTruncCutoff χ n) x v|≤londonTruncScale n*C:=by
    intro n x
    rw [(hP n).2.2,abs_mul,abs_of_nonneg (london_trunc_scale_bounds n).1.le]
    exact mul_le_mul_of_nonneg_left (hC _) (london_trunc_scale_bounds n).1.le
  have hDerB':∀n:ℕ,∀x:X,|fderiv ℝ (londonTruncCutoff χ n) x v|≤C:=
    fun n x=>(hDerB n x).trans (by nlinarith only [mul_le_mul_of_nonneg_right (london_trunc_scale_bounds n).2 hC0])
  have hDerT:∀x:X,Tendsto (fun n=>fderiv ℝ (londonTruncCutoff χ n) x v) atTop (𝓝 0):=by
    intro x
    apply squeeze_zero_norm (fun n=>hDerB n x)
    simpa using london_trunc_scale_tendsto.mul_const C
  refine ⟨H,?_ ,?_⟩
  · have hDc:=tendsto_integral_of_dominated_convergence (μ:=ν) (bound:=fun x=>(f x)^2)
      (F:=fun n x=>(londonTruncCutoff χ n x*f x-f x)^2) (f:=fun _=>0)
      (fun n=>((H n).1.sub hf).integrable_sq.1) hf.integrable_sq ?_ ?_
    · simpa using hDc
    · intro n
      apply Eventually.of_forall
      intro x
      rw [Real.norm_of_nonneg (sq_nonneg _),show londonTruncCutoff χ n x*f x-f x=(londonTruncCutoff χ n x-1)*f x by ring,mul_pow]
      have hχb: (londonTruncCutoff χ n x-1)^2≤1:=by nlinarith [(hB n x).1,(hB n x).2,mul_nonneg (hB n x).1 (sub_nonneg.mpr (hB n x).2)]
      nlinarith only [mul_le_mul_of_nonneg_right hχb (sq_nonneg (f x))]
    · apply Eventually.of_forall
      intro x
      have HH:=((hT x).mul_const (f x)).sub_const (f x)
      simpa using HH.pow 2
  · have hBd:Integrable (fun x=>2*(D x)^2+2*C^2*(f x)^2) ν:=(hD.integrable_sq.const_mul 2).add (hf.integrable_sq.const_mul (2*C^2))
    have hDc:=tendsto_integral_of_dominated_convergence (μ:=ν) (bound:=fun x=>2*(D x)^2+2*C^2*(f x)^2)
      (F:=fun n x=>(londonTruncWeakSlope χ f D v n x-D x)^2) (f:=fun _=>0)
      (fun n=>((H n).2.1.sub hD).integrable_sq.1) hBd ?_ ?_
    · simpa using hDc
    · intro n
      apply Eventually.of_forall
      intro x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      let a:=londonTruncCutoff χ n x-1
      let c:=fderiv ℝ (londonTruncCutoff χ n) x v
      have hχb:a^2≤1:=by unfold a;nlinarith [(hB n x).1,(hB n x).2,mul_nonneg (hB n x).1 (sub_nonneg.mpr (hB n x).2)]
      have hcb:c^2≤C^2:=by
        simpa [sq_abs,c] using pow_le_pow_left₀ (abs_nonneg c) (hDerB' n x) 2
      have heq:londonTruncWeakSlope χ f D v n x-D x=a*D x+c*f x:=by unfold a c londonTruncWeakSlope;ring
      rw [heq]
      calc
        _≤2*(a*D x)^2+2*(c*f x)^2:=by nlinarith only [sq_nonneg (a*D x-c*f x)]
        _≤_:=by rw [mul_pow,mul_pow];nlinarith only [mul_le_mul_of_nonneg_right hχb (sq_nonneg (D x)),mul_le_mul_of_nonneg_right hcb (sq_nonneg (f x))]
    · apply Eventually.of_forall
      intro x
      have HH:=(((hT x).mul_const (D x)).add ((hDerT x).mul_const (f x))).sub_const (D x)
      simpa [londonTruncWeakSlope] using HH.pow 2

#print axioms actual_london_global_weak_truncation
end
end LondonLower
