import ASEPGenericDyadicJointGaussian
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
abbrev ASEPBrownianVectorPath:=ASEPBrownianPath×ASEPBrownianPath
local instance : MeasurableSpace ASEPBrownianPath := borel _
local instance : BorelSpace ASEPBrownianPath := ⟨rfl⟩
set_option maxHeartbeats 5000000
def asepBrownianNoiseAxis (l:Fin 2)(z:ℕ×Fin 2→ℝ):ASEPBrownianPath:=asepBrownianPathFromNoise (fun j=>z (j,l))
theorem asepBrownianNoiseAxisMeasurable (l:Fin 2):Measurable (asepBrownianNoiseAxis l):=
  asepBrownianPathFromNoiseMeasurable.comp (measurable_pi_lambda _ (fun j=>measurable_pi_apply (j,l)))
def asepBrownianBothGoodNoise:Set (ℕ×Fin 2→ℝ):={z|∀l:Fin 2,(fun j=>z (j,l))∈asepBrownianGoodNoise}
theorem asepBrownianBothGoodNoiseMeasurable:MeasurableSet asepBrownianBothGoodNoise:=by
  have H:asepBrownianBothGoodNoise=⋂l:Fin 2,{z:ℕ×Fin 2→ℝ|(fun j=>z (j,l))∈asepBrownianGoodNoise}:=by ext z;simp [asepBrownianBothGoodNoise]
  rw [H]
  exact MeasurableSet.iInter fun l=> asepBrownianGoodNoiseMeasurable.preimage (measurable_pi_lambda _ (fun j=>measurable_pi_apply (j,l)))
def asepBrownianVectorFromNoise (A B C:ℝ)(z:ℕ×Fin 2→ℝ):ASEPBrownianVectorPath:=
  if z∈asepBrownianBothGoodNoise then
    (A•asepBrownianNoiseAxis 0 z,B•asepBrownianNoiseAxis 0 z+C•asepBrownianNoiseAxis 1 z) else 0
theorem asepBrownianVectorFromNoiseMeasurable (A B C:ℝ):Measurable (asepBrownianVectorFromNoise A B C):=by
  let f:=fun n (z:ℕ×Fin 2→ℝ)=>if z∈asepBrownianBothGoodNoise then B•asepDyadicPolygonMap (fun j=>z (j,0)) n+C•asepDyadicPolygonMap (fun j=>z (j,1)) n else 0
  have hc(l:Fin 2)(n:ℕ):Continuous (fun z:ℕ×Fin 2→ℝ=>asepDyadicPolygonMap (fun j=>z (j,l)) n):=
    (asepDyadicPolygonMapContinuous n).comp (continuous_pi (fun j=>continuous_apply (j,l)))
  have hfm(n:ℕ):Measurable (f n):=Measurable.piecewise asepBrownianBothGoodNoiseMeasurable (((hc 0 n).const_smul B).add ((hc 1 n).const_smul C)).measurable measurable_const
  have h2:Measurable (fun z=>(asepBrownianVectorFromNoise A B C z).2):=by
    apply measurable_of_tendsto_metrizable hfm
    rw [tendsto_pi_nhds]
    intro z
    by_cases hz:z∈asepBrownianBothGoodNoise
    · simp only [f,asepBrownianVectorFromNoise,if_pos hz,asepBrownianNoiseAxis]
      exact ((asepBrownianPathFromNoiseLimit _ (hz 0)).const_smul B).add ((asepBrownianPathFromNoiseLimit _ (hz 1)).const_smul C)
    · simp only [f,asepBrownianVectorFromNoise,if_neg hz,Prod.snd_zero]
      exact tendsto_const_nhds
  have h1:Measurable (fun z=>(asepBrownianVectorFromNoise A B C z).1):=by
    unfold asepBrownianVectorFromNoise
    have e: (fun z:ℕ×Fin 2→ℝ=>(if z∈asepBrownianBothGoodNoise then (A•asepBrownianNoiseAxis 0 z,B•asepBrownianNoiseAxis 0 z+C•asepBrownianNoiseAxis 1 z) else 0).1)=
      fun z=>if z∈asepBrownianBothGoodNoise then A•asepBrownianNoiseAxis 0 z else 0:=by funext z;split <;> simp_all
    rw [e]
    exact Measurable.piecewise asepBrownianBothGoodNoiseMeasurable (measurable_const.smul (asepBrownianNoiseAxisMeasurable 0)) measurable_const
  exact h1.prodMk h2
def asepBrownianVectorLaw (A B C:ℝ):Measure ASEPBrownianVectorPath:=
  Measure.map (asepBrownianVectorFromNoise A B C) (asepInfiniteGaussian (ℕ×Fin 2))
instance (A B C:ℝ):IsProbabilityMeasure (asepBrownianVectorLaw A B C):=
  Measure.isProbabilityMeasure_map (asepBrownianVectorFromNoiseMeasurable A B C).aemeasurable
def asepBrownianVectorDyadicIncrement (n:ℕ)(x:ASEPBrownianVectorPath)(i:Fin (2^n)×Fin 2):ℝ:=
  let f:=if i.2=0 then x.1 else x.2
  f (asepDyadicNode n (i.1.val+1) i.1.isLt)-f (asepDyadicNode n i.1.val i.1.isLt.le)
theorem asepBrownianVectorDyadicIncrementContinuous (n:ℕ):Continuous (fun x:ASEPBrownianVectorPath=>asepBrownianVectorDyadicIncrement n x):=by
  apply continuous_pi
  intro i
  unfold asepBrownianVectorDyadicIncrement
  by_cases hi:i.2=0
  · simp only [hi,if_true]
    exact ((continuous_eval_const _).comp continuous_fst).sub ((continuous_eval_const _).comp continuous_fst)
  · simp only [hi,if_false]
    exact ((continuous_eval_const _).comp continuous_snd).sub ((continuous_eval_const _).comp continuous_snd)
theorem asepBrownianVectorDyadicIncrementAE (A B C:ℝ)(n:ℕ):
    ∀ᵐz∂asepInfiniteGaussian (ℕ×Fin 2),∀i:Fin (2^n),
      asepBrownianVectorDyadicIncrement n (asepBrownianVectorFromNoise A B C z) (i,0)=
        asepDyadicScale n*(A*asepDyadicGaussianIncrement (fun j=>z (j,0)) n i.val) ∧
      asepBrownianVectorDyadicIncrement n (asepBrownianVectorFromNoise A B C z) (i,1)=
        asepDyadicScale n*(B*asepDyadicGaussianIncrement (fun j=>z (j,0)) n i.val+
          C*asepDyadicGaussianIncrement (fun j=>z (j,1)) n i.val):=by
  filter_upwards [asepBrownianBothGoodNoiseAE] with z hz
  intro i
  have H0:=asepBrownianDyadicIncrement (fun j=>z (j,0)) (hz 0) n i.val i.isLt
  have H1:=asepBrownianDyadicIncrement (fun j=>z (j,1)) (hz 1) n i.val i.isLt
  have hg:z∈asepBrownianBothGoodNoise:=hz
  constructor
  · simp [hg,asepBrownianVectorDyadicIncrement,asepBrownianVectorFromNoise,asepBrownianNoiseAxis]
    nlinarith [congrArg (fun x=>A*x) H0]
  · simp [hg,asepBrownianVectorDyadicIncrement,asepBrownianVectorFromNoise,asepBrownianNoiseAxis,show (1:Fin 2)≠0 by decide]
    nlinarith [congrArg (fun x=>B*x) H0,congrArg (fun x=>C*x) H1]
#print axioms asepBrownianNoiseAxisMeasurable
#print axioms asepBrownianVectorFromNoiseMeasurable
#print axioms asepBrownianVectorDyadicIncrementContinuous
#print axioms asepBrownianVectorDyadicIncrementAE
end
end ASEPTwoPin
