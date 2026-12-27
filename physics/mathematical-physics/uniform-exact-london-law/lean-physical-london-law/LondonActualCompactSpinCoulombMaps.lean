import LondonActualCompactSpinLinearCore
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {S:Type*}[Fintype S][DecidableEq S][Nonempty S]
variable {A:(S→Fin 2)→(S→Fin 2)→ℂ}{c:ℂ}
variable (μ:Measure LondonSpace)[IsAddHaarMeasure μ]

def londonSpinNuclearWeight (y:S→LondonSpace)(i j:S)(q:S→LondonSpace):ℝ:=londonCoulombKernel (y i) (q j)
def londonSpinPairWeight (i j:S)(q:S→LondonSpace):ℝ:=londonCoulombKernel (q i) (q j)

lemma londonSpinNuclearWeight_measurable (y:S→LondonSpace)(i j:S):Measurable (londonSpinNuclearWeight y i j):=
  (measurable_norm.comp (measurable_const.sub (measurable_pi_apply j))).inv
lemma londonSpinPairWeight_measurable (i j:S):Measurable (londonSpinPairWeight i j):=
  (measurable_norm.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))).inv

lemma londonSpinNuclearWeight_integrable (y:S→LondonSpace)(hDim:finrank ℝ LondonSpace=3)(σ:S→Fin 2)(i j:S)(f:LondonCompactSpinCore A c):
    Integrable (fun q=>londonSpinNuclearWeight y i j q*‖f.val q σ‖^2) (londonManyMeasure μ S):=by
  have H:=actual_london_complex_coulomb_integrable μ hDim (fun q=>f.val q σ)
    (londonCompactSpinCore_smooth f σ).continuous (londonCompactSpinCore_compact f σ) y (fun _:S=>(0:LondonSpace))
  simpa only [zero_add,londonSpinNuclearWeight] using H.1 i j
lemma londonSpinPairWeight_integrable (hDim:finrank ℝ LondonSpace=3)(σ:S→Fin 2)(i j:S)(f:LondonCompactSpinCore A c):
    Integrable (fun q=>londonSpinPairWeight i j q*‖f.val q σ‖^2) (londonManyMeasure μ S):=by
  have H:=actual_london_complex_coulomb_integrable μ hDim (fun q=>f.val q σ)
    (londonCompactSpinCore_smooth f σ).continuous (londonCompactSpinCore_compact f σ) (fun _:S=>(0:LondonSpace)) (fun _:S=>(0:LondonSpace))
  simpa only [zero_add,londonSpinPairWeight] using H.2.1 i j

lemma londonCompactSpinWeight_memLp (W:(S→LondonSpace)→ℝ)(hW:Measurable W)(h0:∀q,0≤W q)
    (σ:S→Fin 2)(f:LondonCompactSpinCore A c)
    (hI:Integrable (fun q=>W q*‖f.val q σ‖^2) (londonManyMeasure μ S)):
    MemLp (fun q=>(Real.sqrt (W q):ℂ)*f.val q σ) 2 (londonManyMeasure μ S):=by
  apply (memLp_two_iff_integrable_sq_norm
    ((Complex.continuous_ofReal.comp Real.continuous_sqrt).measurable.comp hW |>.aestronglyMeasurable.mul
      (londonCompactSpinCore_smooth f σ).continuous.aestronglyMeasurable)).2
  convert hI using 1
  funext q
  change ‖(Real.sqrt (W q):ℂ)*f.val q σ‖^2=W q*‖f.val q σ‖^2
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (h0 q)]

def londonCompactSpinWeightLinear (W:(S→LondonSpace)→ℝ)(hW:Measurable W)(h0:∀q,0≤W q)
    (σ:S→Fin 2)(hI:∀f:LondonCompactSpinCore A c,
      Integrable (fun q=>W q*‖f.val q σ‖^2) (londonManyMeasure μ S)):
    LondonCompactSpinCore A c→ₗ[ℂ] Lp ℂ 2 (londonManyMeasure μ S) where
  toFun f:=(londonCompactSpinWeight_memLp μ W hW h0 σ f (hI f)).toLp _
  map_add' f g:=by
    rw [←MemLp.toLp_add]
    apply MemLp.toLp_congr
    refine Eventually.of_forall (fun q=>?_)
    change (Real.sqrt (W q):ℂ)*(f.val q σ+g.val q σ)=(Real.sqrt (W q):ℂ)*f.val q σ+(Real.sqrt (W q):ℂ)*g.val q σ
    ring
  map_smul' a f:=by
    rw [←MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    refine Eventually.of_forall (fun q=>?_)
    change (Real.sqrt (W q):ℂ)*(a*f.val q σ)=a*((Real.sqrt (W q):ℂ)*f.val q σ)
    ring

def londonCompactSpinNuclearLinear (y:S→LondonSpace)(hDim:finrank ℝ LondonSpace=3)(σ:S→Fin 2)(i j:S):
    LondonCompactSpinCore A c→ₗ[ℂ] Lp ℂ 2 (londonManyMeasure μ S):=
  londonCompactSpinWeightLinear μ (londonSpinNuclearWeight y i j) (londonSpinNuclearWeight_measurable y i j)
    (fun q=>by unfold londonSpinNuclearWeight londonCoulombKernel;positivity) σ
    (londonSpinNuclearWeight_integrable μ y hDim σ i j)
def londonCompactSpinPairLinear (hDim:finrank ℝ LondonSpace=3)(σ:S→Fin 2)(i j:S):
    LondonCompactSpinCore A c→ₗ[ℂ] Lp ℂ 2 (londonManyMeasure μ S):=
  londonCompactSpinWeightLinear μ (londonSpinPairWeight i j) (londonSpinPairWeight_measurable i j)
    (fun q=>by unfold londonSpinPairWeight londonCoulombKernel;positivity) σ
    (londonSpinPairWeight_integrable μ hDim σ i j)

theorem londonCompactSpinWeight_norm (W:(S→LondonSpace)→ℝ)(hW:Measurable W)(h0:∀q,0≤W q)
    (σ:S→Fin 2)(hI:∀f:LondonCompactSpinCore A c,
      Integrable (fun q=>W q*‖f.val q σ‖^2) (londonManyMeasure μ S))
    (f:LondonCompactSpinCore A c):
    ‖londonCompactSpinWeightLinear μ W hW h0 σ hI f‖^2=
      ∫q,W q*‖f.val q σ‖^2∂londonManyMeasure μ S:=by
  rw [LondonOperator.lpL2_complex_norm_sq]
  unfold londonCompactSpinWeightLinear
  apply integral_congr_ae
  filter_upwards [(londonCompactSpinWeight_memLp μ W hW h0 σ f (hI f)).coeFn_toLp] with q hq
  change ‖((londonCompactSpinWeight_memLp μ W hW h0 σ f (hI f)).toLp _) q‖^2=_
  rw [hq,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (h0 q)]

theorem londonCompactSpinNuclear_norm (y:S→LondonSpace)(hDim:finrank ℝ LondonSpace=3)(σ:S→Fin 2)(i j:S)(f:LondonCompactSpinCore A c):
    ‖londonCompactSpinNuclearLinear μ y hDim σ i j f‖^2=
      ∫q,londonCoulombKernel (y i) (q j)*‖f.val q σ‖^2∂londonManyMeasure μ S:=
  londonCompactSpinWeight_norm μ _ _ _ _ _ f
theorem londonCompactSpinPair_norm (hDim:finrank ℝ LondonSpace=3)(σ:S→Fin 2)(i j:S)(f:LondonCompactSpinCore A c):
    ‖londonCompactSpinPairLinear μ hDim σ i j f‖^2=
      ∫q,londonCoulombKernel (q i) (q j)*‖f.val q σ‖^2∂londonManyMeasure μ S:=
  londonCompactSpinWeight_norm μ _ _ _ _ _ f

#print axioms londonCompactSpinNuclear_norm
#print axioms londonCompactSpinPair_norm
end
end LondonLower
