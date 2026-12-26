import LondonActualGlobalComplexH1Limit
import LondonActualGlobalUniformC6Lower
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][MeasurableSpace E][BorelSpace E][FiniteDimensional ℝ E]
variable (μ:Measure E)[IsAddHaarMeasure μ]
variable {S I:Type*}[Fintype S][DecidableEq S][Fintype I][DecidableEq I]

def londonWeakSpinfulEnergy (b:I→E)(y:S→E)(U:LondonPhysicalWeakSpinData (S:=S) μ b):ℝ:=
    (1/2:ℝ)*(∑σ:S→Fin 2,∑i:S,∑j:I,∫q,‖U.slopes q σ i j‖^2 ∂londonManyMeasure μ S) +
    ∑σ:S→Fin 2,∫q,londonLiteralCoulombPotential y q*‖U.wave q σ‖^2 ∂londonManyMeasure μ S

lemma london_component_Coulomb_limit (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (f:(S→E)→ℂ)(hf:MemLp f 2 (londonManyMeasure μ S))
    (D:S→I→(S→E)→ℂ)(hD:∀i j,MemLp (D i j) 2 (londonManyMeasure μ S))
    (g:ℕ→(S→E)→ℂ)(hg:∀n,ContDiff ℝ 1 (g n))(hgS:∀n,HasCompactSupport (g n))
    (hF:Tendsto (fun n=>∫q,‖g n q-f q‖^2 ∂londonManyMeasure μ S) atTop (𝓝 0))
    (hG:∀i j,Tendsto (fun n=>∫q,‖fderiv ℝ (g n) q (Pi.single i (b j))-D i j q‖^2 ∂londonManyMeasure μ S) atTop (𝓝 0))
    (i:S)(c:(LondonExceptOne i→E)→E)(hc:Measurable c):
    let W:=fun q:S→E=>londonCoulombKernel (q i) (c ((londonSingleCoordinateSplit (X:=E) i) q).2)
    let ν:=londonManyMeasure μ S
    Integrable (fun q=>W q*‖f q‖^2) ν ∧
      Tendsto (fun n=>∫q,W q*‖g n q‖^2 ∂ν) atTop (𝓝 (∫q,W q*‖f q‖^2 ∂ν)):=by
  intro W ν
  have hW:Measurable W:=by
    unfold W londonCoulombKernel
    exact (measurable_norm.comp ((measurable_pi_apply i).sub (hc.comp (measurable_snd.comp (londonSingleCoordinateSplit (X:=E) i).measurable)))).inv
  have h0(q:S→E):0≤W q:=by unfold W londonCoulombKernel;positivity
  have hCore(F:(S→E)→ℝ)(hF0:ContDiff ℝ 1 F)(hFS:HasCompactSupport F):
      Integrable (fun q=>W q*(F q)^2) ν ∧
      (∫q,W q*(F q)^2 ∂ν)≤(∑j:I,∫q,(fderiv ℝ F q (Pi.single i (b j)))^2 ∂ν)+(∫q,(F q)^2 ∂ν):=by
    refine ⟨(actual_london_compact_coordinate_coulomb μ hDim F hF0.continuous hFS i c hc).1,?_⟩
    have H:=actual_london_moving_Coulomb_core_bound μ hDim b F hF0 hFS i c hc
    dsimp only at H
    have H0:0≤(∑j:I,∫q,(fderiv ℝ F q (Pi.single i (b j)))^2 ∂ν)+(∫q,(F q)^2 ∂ν):=by
      exact add_nonneg (Finset.sum_nonneg (fun j _=>integral_nonneg (fun q=>sq_nonneg _))) (integral_nonneg (fun q=>sq_nonneg _))
    linarith only [H,H0]
  exact actual_london_complex_weighted_H1_limit ν W hW h0 (fun j=>Pi.single i (b j)) hCore f hf (D i) (hD i) g hg hgS hF (hG i)

lemma london_full_Coulomb_integral_split
    (y:S→E)(f:(S→E)→ℂ)
    (hM:Integrable (fun q=>‖f q‖^2) (londonManyMeasure μ S))
    (hN:∀i j:S,Integrable (fun q=>londonCoulombKernel (y i) (q j)*‖f q‖^2) (londonManyMeasure μ S))
    (hP:∀i j:S,Integrable (fun q=>londonCoulombKernel (q i) (q j)*‖f q‖^2) (londonManyMeasure μ S)):
    let ν:=londonManyMeasure μ S
    Integrable (fun q=>londonLiteralCoulombPotential y q*‖f q‖^2) ν ∧
    (∫q,londonLiteralCoulombPotential y q*‖f q‖^2 ∂ν)=
      -(∑i:S,∑j:S,∫q,londonCoulombKernel (y i) (q j)*‖f q‖^2 ∂ν)+
      (1/2:ℝ)*(∑i:S,∑j:S,londonCoulombKernel (y i) (y j))*(∫q,‖f q‖^2 ∂ν)+
      (1/2:ℝ)*(∑i:S,∑j:S,∫q,londonCoulombKernel (q i) (q j)*‖f q‖^2 ∂ν):=by
  intro ν
  let N:=fun q:S→E=>∑i:S,∑j:S,londonCoulombKernel (y i) (q j)*‖f q‖^2
  let P:=fun q:S→E=>∑i:S,∑j:S,londonCoulombKernel (q i) (q j)*‖f q‖^2
  let k:ℝ:=(1/2:ℝ)*(∑i:S,∑j:S,londonCoulombKernel (y i) (y j))
  have hNI:Integrable N ν:=integrable_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hN i j))
  have hPI:Integrable P ν:=integrable_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hP i j))
  have hK:Integrable (fun q=>k*‖f q‖^2) ν:=hM.const_mul _
  have hE:(fun q=>londonLiteralCoulombPotential y q*‖f q‖^2)=fun q=> -N q+k*‖f q‖^2+(1/2:ℝ)*P q:=by
    funext q;unfold londonLiteralCoulombPotential N P k; simp_rw [←Finset.sum_mul];ring
  rw [hE]
  refine ⟨(hNI.neg.add hK).add (hPI.const_mul _),?_⟩
  have hA:Integrable (fun q=> -N q+k*‖f q‖^2) ν:=hNI.neg.add hK
  have hB:Integrable (fun q=>(1/2:ℝ)*P q) ν:=hPI.const_mul _
  have hNeg:Integrable (fun q=> -N q) ν:=hNI.neg
  rw [integral_add hA hB,integral_add hNeg hK,integral_neg,integral_const_mul,integral_const_mul]
  unfold N P k
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hN i j)),
      integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hP i j))]
  simp_rw [integral_finset_sum _ (fun j _=>hN _ j),integral_finset_sum _ (fun j _=>hP _ j)]
  rfl

/-- Actual full complex Coulomb potential expectation: integrability
and convergence under the strong H¹ approximants, with both electron
pair and nuclear attraction included, not an abstract potential. -/
theorem actual_london_full_Coulomb_limit (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (y:S→E)(f:(S→E)→ℂ)(hf:MemLp f 2 (londonManyMeasure μ S))
    (D:S→I→(S→E)→ℂ)(hD:∀i j,MemLp (D i j) 2 (londonManyMeasure μ S))
    (g:ℕ→(S→E)→ℂ)(hg:∀n,ContDiff ℝ 1 (g n))(hgS:∀n,HasCompactSupport (g n))
    (hF:Tendsto (fun n=>∫q,‖g n q-f q‖^2 ∂londonManyMeasure μ S) atTop (𝓝 0))
    (hG:∀i j,Tendsto (fun n=>∫q,‖fderiv ℝ (g n) q (Pi.single i (b j))-D i j q‖^2 ∂londonManyMeasure μ S) atTop (𝓝 0)):
    let ν:=londonManyMeasure μ S
    Integrable (fun q=>londonLiteralCoulombPotential y q*‖f q‖^2) ν ∧
    Tendsto (fun n=>∫q,londonLiteralCoulombPotential y q*‖g n q‖^2 ∂ν) atTop
      (𝓝 (∫q,londonLiteralCoulombPotential y q*‖f q‖^2 ∂ν)):=by
  intro ν
  have hgL(n:ℕ):MemLp (g n) 2 ν:=(hg n).continuous.memLp_of_hasCompactSupport (hgS n)
  have hMass:=london_L2_square_limit_complex ν f hf g hgL hF
  have hN(i j:S):Integrable (fun q=>londonCoulombKernel (y i) (q j)*‖f q‖^2) ν ∧
      Tendsto (fun n=>∫q,londonCoulombKernel (y i) (q j)*‖g n q‖^2 ∂ν) atTop
        (𝓝 (∫q,londonCoulombKernel (y i) (q j)*‖f q‖^2 ∂ν)):=by
    simp_rw [london_literal_coulomb_swap (y i)]
    exact london_component_Coulomb_limit μ hDim b f hf D hD g hg hgS hF hG j (fun _=>y i) measurable_const
  have hP(i j:S):Integrable (fun q=>londonCoulombKernel (q i) (q j)*‖f q‖^2) ν ∧
      Tendsto (fun n=>∫q,londonCoulombKernel (q i) (q j)*‖g n q‖^2 ∂ν) atTop
        (𝓝 (∫q,londonCoulombKernel (q i) (q j)*‖f q‖^2 ∂ν)):=by
    by_cases hij:j=i
    · subst j;simp [londonCoulombKernel]
    · have H:=london_component_Coulomb_limit μ hDim b f hf D hD g hg hgS hF hG i
          (fun z=>z ⟨j,hij⟩) (measurable_pi_apply _)
      simpa only [london_single_coordinate_split_apply] using H
  have hfE:=london_full_Coulomb_integral_split μ y f hf.norm.integrable_sq (fun i j=>(hN i j).1) (fun i j=>(hP i j).1)
  have hgE(n:ℕ):=london_full_Coulomb_integral_split μ y (g n) (hgL n).norm.integrable_sq
    (fun i j=>by simpa only [zero_add] using (actual_london_complex_coulomb_integrable μ hDim (g n) (hg n).continuous (hgS n) y (fun _:S=>(0:E))).1 i j)
    (fun i j=>by simpa only [zero_add] using (actual_london_complex_coulomb_integrable μ hDim (g n) (hg n).continuous (hgS n) y (fun _:S=>(0:E))).2.1 i j)
  refine ⟨hfE.1,?_⟩
  rw [hfE.2]
  have HN:=tendsto_finset_sum Finset.univ (fun i _=>tendsto_finset_sum Finset.univ (fun j _=>(hN i j).2))
  have HP:=tendsto_finset_sum Finset.univ (fun i _=>tendsto_finset_sum Finset.univ (fun j _=>(hP i j).2))
  have H:= (HN.neg.add (hMass.const_mul ((1/2:ℝ)*(∑i:S,∑j:S,londonCoulombKernel (y i) (y j))))).add (HP.const_mul (1/2:ℝ))
  convert H using 1
  funext n
  exact (hgE n).2

#print axioms actual_london_full_Coulomb_limit
end
end LondonLower
