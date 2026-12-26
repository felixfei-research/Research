import LondonActualCanonicalUniformUpper
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 8500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {μ:Measure E} [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]
variable {hDim:Module.finrank ℝ E=3}{b:OrthonormalBasis I ℝ E}

def londonCoreKineticDensity (f:LondonOddSmoothCore μ hDim b)(p:E×E):ℝ:=
  (∑j:I,(fderiv ℝ f.val p (b j,0))^2)+(∑j:I,(fderiv ℝ f.val p (0,b j))^2)
def londonCorePotentialDensity (f:LondonOddSmoothCore μ hDim b)(p:E×E):ℝ:=
  (‖p.1‖⁻¹+‖p.2‖⁻¹)*(f.val p)^2

def londonCoreKinetic (f:LondonOddSmoothCore μ hDim b):ℝ:=∫p:E×E,londonCoreKineticDensity f p ∂μ.prod μ
def londonCorePotential (f:LondonOddSmoothCore μ hDim b):ℝ:=∫p:E×E,londonCorePotentialDensity f p ∂μ.prod μ
def londonCoreMass (f:LondonOddSmoothCore μ hDim b):ℝ:=∫p:E×E,(f.val p)^2 ∂μ.prod μ

/-- Actual compact pair gradients in both coordinates, not formal
abstract energy labels. -/
lemma london_core_gradient_memLp (f:LondonOddSmoothCore μ hDim b):
    (∀j:I,MemLp (fun p:E×E=>fderiv ℝ f.val p (b j,0)) 2 (μ.prod μ) ∧
      MemLp (fun p:E×E=>fderiv ℝ f.val p (0,b j)) 2 (μ.prod μ)):=by
  let ψ:=london_core_to_compact_pair f
  have H:=actual_london_smooth_compact_pair_form_domain μ hDim ψ.wave ψ.smooth ψ.radius_nonneg ψ.suppL ψ.suppR b
  intro j
  exact ⟨(london_pair_smooth_slopes ψ.wave ψ.smooth (b j)).1 ▸ (H.2.1 j).1,
    (london_pair_smooth_slopes ψ.wave ψ.smooth (b j)).2 ▸ (H.2.1 j).2⟩

lemma london_core_kinetic_integrable (f:LondonOddSmoothCore μ hDim b):Integrable (londonCoreKineticDensity f) (μ.prod μ):=by
  unfold londonCoreKineticDensity
  exact (integrable_finset_sum _ (fun j _=>((london_core_gradient_memLp f j).1).integrable_sq)).add
    (integrable_finset_sum _ (fun j _=>((london_core_gradient_memLp f j).2).integrable_sq))

lemma london_core_potential_integrable (f:LondonOddSmoothCore μ hDim b):Integrable (londonCorePotentialDensity f) (μ.prod μ):=by
  let ψ:=london_core_to_compact_pair f
  have H:=actual_london_smooth_compact_pair_form_domain μ hDim ψ.wave ψ.smooth ψ.radius_nonneg ψ.suppL ψ.suppR b
  have hF:=H.1.integrable_sq
  have hp1:Integrable (fun p:E×E=>‖p.1‖⁻¹*(f.val p)^2) (μ.prod μ):=by
    apply (hF.add H.2.2.1).mono'
    · exact (continuous_norm.comp continuous_fst).measurable.inv.mul ((london_core_smooth f).continuous.pow 2).measurable |>.aestronglyMeasurable
    · refine Eventually.of_forall (fun p=>?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg p.1)) (sq_nonneg _))]
      have hN:0≤‖p.1‖⁻¹:=inv_nonneg.mpr (norm_nonneg _)
      have hA:=le_abs_self (1-2*‖p.1‖⁻¹)
      have hB:=neg_le_abs (1-2*‖p.1‖⁻¹)
      change ‖p.1‖⁻¹*(f.val p)^2≤(f.val p)^2+|1-2*‖p.1‖⁻¹| *(f.val p)^2
      exact (mul_le_mul_of_nonneg_right (by linarith only [hN,hA,hB,abs_nonneg (1-2*‖p.1‖⁻¹)]:‖p.1‖⁻¹≤1+|1-2*‖p.1‖⁻¹|) (sq_nonneg _)).trans_eq (by ring)
  have hp2:Integrable (fun p:E×E=>‖p.2‖⁻¹*(f.val p)^2) (μ.prod μ):=by
    apply (hF.add H.2.2.2.1).mono'
    · exact (continuous_norm.comp continuous_snd).measurable.inv.mul ((london_core_smooth f).continuous.pow 2).measurable |>.aestronglyMeasurable
    · refine Eventually.of_forall (fun p=>?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg p.2)) (sq_nonneg _))]
      have hN:0≤‖p.2‖⁻¹:=inv_nonneg.mpr (norm_nonneg _)
      have hA:=le_abs_self (1-2*‖p.2‖⁻¹)
      have hB:=neg_le_abs (1-2*‖p.2‖⁻¹)
      change ‖p.2‖⁻¹*(f.val p)^2≤(f.val p)^2+|1-2*‖p.2‖⁻¹| *(f.val p)^2
      exact (mul_le_mul_of_nonneg_right (by linarith only [hN,hA,hB,abs_nonneg (1-2*‖p.2‖⁻¹)]:‖p.2‖⁻¹≤1+|1-2*‖p.2‖⁻¹|) (sq_nonneg _)).trans_eq (by ring)
  exact (hp1.add hp2).congr (Eventually.of_forall (fun p=>by unfold londonCorePotentialDensity;simp only [Pi.add_apply,add_mul]))

/-- Exact physical core Coulomb form split into kinetic, mass and
Coulomb potential ledgers. All three are true finite integrals. -/
theorem actual_london_core_kinetic_potential_identity (f:LondonOddSmoothCore μ hDim b):
    londonCoreBilinear f f=(1/2:ℝ)*londonCoreKinetic f+londonCoreMass f-londonCorePotential f ∧
    0≤londonCoreKinetic f ∧ 0≤londonCoreMass f ∧ 0≤londonCorePotential f:=by
  have hT:=london_core_kinetic_integrable f
  have hV:=london_core_potential_integrable f
  have hM:Integrable (fun p:E×E=>(f.val p)^2) (μ.prod μ):=(london_core_mass_memLp f).integrable_sq
  have H:(fun p:E×E=>londonEnergyDensity b f.val f.val p)=fun p=>(1/2:ℝ)*londonCoreKineticDensity f p+(f.val p)^2-londonCorePotentialDensity f p:=by
    funext p;unfold londonEnergyDensity londonCoreKineticDensity londonCorePotentialDensity
    simp_rw [pow_two];ring
  refine ⟨?_,?_,?_,?_⟩
  · unfold londonCoreBilinear londonCoreKinetic londonCoreMass londonCorePotential
    rw [H]
    have hTM:Integrable (fun p:E×E=>(1/2:ℝ)*londonCoreKineticDensity f p+(f.val p)^2) (μ.prod μ):=(hT.const_mul _).add hM
    rw [integral_sub hTM hV,integral_add (hT.const_mul _) hM,integral_const_mul]
  · exact integral_nonneg (fun p=>by unfold londonCoreKineticDensity; positivity)
  · exact integral_nonneg (fun _=>sq_nonneg _)
  · exact integral_nonneg (fun p=>by unfold londonCorePotentialDensity; positivity)

#print axioms actual_london_core_kinetic_potential_identity
end
end LondonLower
