import LondonActualOddEnergySubmodule
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {μ:Measure E} [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]
variable {hDim:Module.finrank ℝ E=3}{b:OrthonormalBasis I ℝ E}

abbrev LondonCoreFn:=E×E→ℝ

def londonEnergyDensity (b:OrthonormalBasis I ℝ E)(f g:E×E→ℝ)(p:E×E):ℝ:=
    (1/2:ℝ)*((∑j:I,fderiv ℝ f p (b j,0)*fderiv ℝ g p (b j,0))+
      (∑j:I,fderiv ℝ f p (0,b j)*fderiv ℝ g p (0,b j))+
      (2-2*‖p.1‖⁻¹-2*‖p.2‖⁻¹)*f p*g p)

def londonCoreBilinear (f g:LondonOddSmoothCore μ hDim b):ℝ:=∫p:E×E,londonEnergyDensity b f.val g.val p ∂μ.prod μ

lemma london_energy_density_diag (f:LondonOddSmoothCore μ hDim b)(p:E×E):
    londonEnergyDensity b f.val f.val p=londonPairLeftDensity b (london_core_to_compact_pair f).wave p.1 p.2+
       londonPairRightDensity b (london_core_to_compact_pair f).wave p.1 p.2:=by
  let ψ:=london_core_to_compact_pair f
  unfold londonEnergyDensity londonPairLeftDensity londonPairRightDensity
  change (1/2:ℝ)*_=(1/2:ℝ)*((∑j:I,londonPairSlopeL ψ.wave p.1 p.2 (b j)^2)+(1-2*‖p.1‖⁻¹)*(ψ.wave p.1 p.2)^2)+
    (1/2:ℝ)*((∑j:I,londonPairSlopeR ψ.wave p.1 p.2 (b j)^2)+(1-2*‖p.2‖⁻¹)*(ψ.wave p.1 p.2)^2)
  have HL:∀j:I,londonPairSlopeL ψ.wave p.1 p.2 (b j)=fderiv ℝ f.val p (b j,0):=fun j=>congrFun (london_pair_smooth_slopes ψ.wave ψ.smooth (b j)).1 p
  have HR:∀j:I,londonPairSlopeR ψ.wave p.1 p.2 (b j)=fderiv ℝ f.val p (0,b j):=fun j=>congrFun (london_pair_smooth_slopes ψ.wave ψ.smooth (b j)).2 p
  simp_rw [HL,HR,pow_two]
  change (1/2:ℝ)*_=(1/2:ℝ)*((∑j:I,_)+(1-2*‖p.1‖⁻¹)*_)+(1/2:ℝ)*((∑j:I,_)+(1-2*‖p.2‖⁻¹)*_)
  change (1/2:ℝ)*((∑j:I,fderiv ℝ f.val p (b j,0)*fderiv ℝ f.val p (b j,0))+(∑j:I,fderiv ℝ f.val p (0,b j)*fderiv ℝ f.val p (0,b j))+(2-2*‖p.1‖⁻¹-2*‖p.2‖⁻¹)*f.val p*f.val p)=_
  unfold ψ london_core_to_compact_pair
  dsimp only
  ring

lemma london_energy_density_symm (f g:LondonOddSmoothCore μ hDim b)(p:E×E):londonEnergyDensity b f.val g.val p=londonEnergyDensity b g.val f.val p:=by
  unfold londonEnergyDensity
  have HL:(∑j:I,fderiv ℝ f.val p (b j,0)*fderiv ℝ g.val p (b j,0))=(∑j:I,fderiv ℝ g.val p (b j,0)*fderiv ℝ f.val p (b j,0)):=Finset.sum_congr rfl (fun j _=>mul_comm _ _)
  have HR:(∑j:I,fderiv ℝ f.val p (0,b j)*fderiv ℝ g.val p (0,b j))=(∑j:I,fderiv ℝ g.val p (0,b j)*fderiv ℝ f.val p (0,b j)):=Finset.sum_congr rfl (fun j _=>mul_comm _ _)
  rw [HL,HR];ring

lemma london_energy_density_add_left (f g h:LondonOddSmoothCore μ hDim b)(p:E×E):
    londonEnergyDensity b (f+g).val h.val p=londonEnergyDensity b f.val h.val p+londonEnergyDensity b g.val h.val p:=by
  have hf:HasFDerivAt f.val (fderiv ℝ f.val p) p:=((london_core_smooth f).differentiable (by norm_num) p).hasFDerivAt
  have hg:HasFDerivAt g.val (fderiv ℝ g.val p) p:=((london_core_smooth g).differentiable (by norm_num) p).hasFDerivAt
  have H:(fderiv ℝ (f+g).val p)=fderiv ℝ f.val p+fderiv ℝ g.val p:=(hf.add hg).fderiv
  unfold londonEnergyDensity
  simp_rw [H,ContinuousLinearMap.add_apply,add_mul,Finset.sum_add_distrib]
  change (1/2:ℝ)*(_+_+(2-2*‖p.1‖⁻¹-2*‖p.2‖⁻¹)*(f.val p+g.val p)*h.val p)=_
  ring

lemma london_energy_density_smul_left (a:ℝ)(f h:LondonOddSmoothCore μ hDim b)(p:E×E):
    londonEnergyDensity b (a•f).val h.val p=a*londonEnergyDensity b f.val h.val p:=by
  have hf:HasFDerivAt f.val (fderiv ℝ f.val p) p:=((london_core_smooth f).differentiable (by norm_num) p).hasFDerivAt
  have H:fderiv ℝ (a•f).val p=a•fderiv ℝ f.val p:=(hf.const_smul a).fderiv
  unfold londonEnergyDensity
  simp_rw [H,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum]
  rw [show (a•f).val p=a*f.val p from rfl]
  ring

lemma london_energy_density_diag_integrable (f:LondonOddSmoothCore μ hDim b):Integrable (londonEnergyDensity b f.val f.val) (μ.prod μ):=by
  let ψ:=london_core_to_compact_pair f
  have h:=actual_london_smooth_compact_pair_form_domain μ hDim ψ.wave ψ.smooth ψ.radius_nonneg ψ.suppL ψ.suppR b
  exact (h.2.2.2.2.1.add h.2.2.2.2.2).congr (Eventually.of_forall (fun p=>(london_energy_density_diag f p).symm))

lemma london_energy_density_integrable (f g:LondonOddSmoothCore μ hDim b):Integrable (londonEnergyDensity b f.val g.val) (μ.prod μ):=by
  have H:=(((london_energy_density_diag_integrable (f+g)).sub (london_energy_density_diag_integrable f)).sub (london_energy_density_diag_integrable g)).const_mul (1/2:ℝ)
  apply H.congr
  refine Eventually.of_forall (fun p=>?_)
  simp only [Pi.sub_apply]
  change (1/2:ℝ)*(londonEnergyDensity b (f+g).val (f+g).val p-londonEnergyDensity b f.val f.val p-londonEnergyDensity b g.val g.val p)=_
  rw [london_energy_density_add_left f g (f+g),london_energy_density_symm f (f+g),london_energy_density_symm g (f+g),london_energy_density_add_left f g f,london_energy_density_add_left f g g,london_energy_density_symm g f]
  ring

lemma london_core_bilinear_diag (f:LondonOddSmoothCore μ hDim b):londonCoreBilinear f f=londonPairAtomicForm μ b (london_core_to_compact_pair f).wave:=by
  unfold londonCoreBilinear londonPairAtomicForm
  exact integral_congr_ae (Eventually.of_forall (london_energy_density_diag f))

lemma london_core_bilinear_symm (f g:LondonOddSmoothCore μ hDim b):londonCoreBilinear f g=londonCoreBilinear g f:=
  integral_congr_ae (Eventually.of_forall (london_energy_density_symm f g))

lemma london_core_bilinear_add (f g h:LondonOddSmoothCore μ hDim b):londonCoreBilinear (f+g) h=londonCoreBilinear f h+londonCoreBilinear g h:=by
  unfold londonCoreBilinear
  simp_rw [london_energy_density_add_left f g h]
  rw [integral_add (london_energy_density_integrable f h) (london_energy_density_integrable g h)]

lemma london_core_bilinear_smul (a:ℝ)(f h:LondonOddSmoothCore μ hDim b):londonCoreBilinear (a•f) h=a*londonCoreBilinear f h:=by
  unfold londonCoreBilinear
  simp_rw [london_energy_density_smul_left a f h]
  rw [integral_const_mul]

lemma london_core_bilinear_coercive (f:LondonOddSmoothCore μ hDim b):
    (3/4:ℝ)*(∫p:E×E,(f.val p)^2 ∂μ.prod μ)≤londonCoreBilinear f f:=by
  rw [london_core_bilinear_diag]
  exact actual_london_odd_core_coercive f

/-- Positive definite physical energy form on the literal compact
odd/odd vector space; nondegeneracy is actual L2 coercivity and
continuity, not a stipulated norm. -/
theorem actual_london_core_bilinear_definite (f:LondonOddSmoothCore μ hDim b):
    0≤londonCoreBilinear f f ∧ (londonCoreBilinear f f=0→f=0):=by
  have hN:0≤∫p:E×E,(f.val p)^2 ∂μ.prod μ:=integral_nonneg (fun p=>sq_nonneg _)
  have hG:=london_core_bilinear_coercive f
  refine ⟨by linarith only [hG,hN],?_⟩
  intro h0
  have hM:(∫p:E×E,(f.val p)^2 ∂μ.prod μ)=0:=by linarith only [hG,hN,h0]
  have hAE:∀ᵐp:E×E ∂μ.prod μ,f.val p=0:=by
    have H:=(integral_eq_zero_iff_of_nonneg (fun p=>sq_nonneg (f.val p)) (london_core_mass_memLp f).integrable_sq).1 hM
    filter_upwards [H] with p hp
    exact pow_eq_zero hp
  apply Subtype.ext
  funext p
  change f.val p=0
  by_contra hp
  let U:={q:E×E|f.val q≠0}
  have hOpen:IsOpen U:=(isOpen_ne : IsOpen {x:ℝ | x≠0}).preimage (london_core_smooth f).continuous
  have hPos:0<(μ.prod μ) U:=hOpen.measure_pos _ ⟨p,hp⟩
  have hZero:(μ.prod μ) U=0:=ae_iff.mp hAE
  rw [hZero] at hPos
  exact (lt_irrefl _) hPos

#print axioms actual_london_core_bilinear_definite
end
end LondonLower
