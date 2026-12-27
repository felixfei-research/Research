import LondonActualGlobalTotalSpinLondonLaw
import LondonActualGlobalFormCoercivity
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][MeasurableSpace E][BorelSpace E][FiniteDimensional ℝ E]
variable (μ:Measure E)[IsAddHaarMeasure μ]
variable {S I:Type*}[Fintype S][DecidableEq S][Fintype I][DecidableEq I]

lemma london_compact_real_weak_derivative {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    [FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X](ν:Measure X)[IsAddHaarMeasure ν]
    (f:X→ℝ)(hf:ContDiff ℝ 1 f)(hc:HasCompactSupport f)(v:X):
    londonWeakDirectional ν v f (fun q=>fderiv ℝ f q v):=by
  obtain ⟨K,hK⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by norm_num)
  apply actual_london_weak_directional_of_compact ν v f _ hf.continuous hc
    (london_compact_lipschitz_direction_inc _ _ ⟨K,hK⟩)
  apply Eventually.of_forall
  intro q
  have hLine:HasDerivAt (fun t:ℝ=>q+t•v) v 0:=by
    simpa only [id_eq,one_smul,zero_add] using (hasDerivAt_const (x:=0) q).add ((hasDerivAt_id (0:ℝ)).smul_const v)
  have hAt:HasFDerivAt f (fderiv ℝ f q) (q+(0:ℝ)•v):=by
    simpa only [zero_smul,add_zero] using (hf.differentiable le_rfl q).hasFDerivAt
  exact hAt.comp_hasDerivAt 0 hLine

/-- Every literal compact C¹ spin wave is an actual physical weak form
vector, with its exact classical slopes as representatives. -/
def londonCompactWeakData (b:I→E)(g:(S→E)→(S→Fin 2)→ℂ)
    (hg:∀σ,ContDiff ℝ 1 (fun q=>g q σ))(hc:∀σ,HasCompactSupport (fun q=>g q σ)):
    LondonPhysicalWeakSpinData (S:=S) μ b where
  wave:=g
  slopes:=fun q σ i j=>fderiv ℝ (fun x=>g x σ) q (Pi.single i (b j))
  wave_measurable σ:=(hg σ).continuous.measurable
  slopes_measurable σ i j:=((hg σ).continuous_fderiv le_rfl |>.clm_apply continuous_const).measurable
  wave_memLp σ:=(hg σ).continuous.memLp_of_hasCompactSupport (hc σ)
  slopes_memLp σ i j:=((hg σ).continuous_fderiv le_rfl |>.clm_apply continuous_const).memLp_of_hasCompactSupport
    (((hc σ).fderiv ℝ).comp_left (g:=fun A:(S→E)→L[ℝ]ℂ=>A (Pi.single i (b j))) (by simp))
  weak_re σ i j:=by
    have hF:ContDiff ℝ 1 (fun q=>(g q σ).re):=Complex.reCLM.contDiff.comp (hg σ)
    have hC:HasCompactSupport (fun q=>(g q σ).re):=(hc σ).comp_left (g:=Complex.re) (by simp)
    have H:=london_compact_real_weak_derivative (londonManyMeasure μ S) _ hF hC (Pi.single i (b j))
    have hEq: (fun q=>fderiv ℝ (fun x=>(g x σ).re) q (Pi.single i (b j)))=
      (fun q=>(fderiv ℝ (fun x=>g x σ) q (Pi.single i (b j))).re):=by
      funext q
      exact congrArg (fun A:(S→E)→L[ℝ]ℝ=>A (Pi.single i (b j)))
        ((Complex.reCLM.hasFDerivAt.comp q ((hg σ).differentiable le_rfl q).hasFDerivAt).fderiv)
    rw [hEq] at H;exact H
  weak_im σ i j:=by
    have hF:ContDiff ℝ 1 (fun q=>(g q σ).im):=Complex.imCLM.contDiff.comp (hg σ)
    have hC:HasCompactSupport (fun q=>(g q σ).im):=(hc σ).comp_left (g:=Complex.im) (by simp)
    have H:=london_compact_real_weak_derivative (londonManyMeasure μ S) _ hF hC (Pi.single i (b j))
    have hEq: (fun q=>fderiv ℝ (fun x=>(g x σ).im) q (Pi.single i (b j)))=
      (fun q=>(fderiv ℝ (fun x=>g x σ) q (Pi.single i (b j))).im):=by
      funext q
      exact congrArg (fun A:(S→E)→L[ℝ]ℝ=>A (Pi.single i (b j)))
        ((Complex.imCLM.hasFDerivAt.comp q ((hg σ).differentiable le_rfl q).hasFDerivAt).fderiv)
    rw [hEq] at H;exact H

theorem londonCompactWeakData_energy (hDim:Module.finrank ℝ E=3)(b:I→E)(y:S→E)
    (g:(S→E)→(S→Fin 2)→ℂ)(hg:∀σ,ContDiff ℝ 1 (fun q=>g q σ))
    (hc:∀σ,HasCompactSupport (fun q=>g q σ)):
    londonWeakSpinfulEnergy μ b y (londonCompactWeakData μ b g hg hc)=
      londonSpinfulLiteralEnergy μ b (londonLiteralCoulombPotential y) g:=by
  rw [london_compact_literal_energy_split μ hDim b y g hg hc]
  rfl

#print axioms londonCompactWeakData
#print axioms londonCompactWeakData_energy
end
end LondonLower
