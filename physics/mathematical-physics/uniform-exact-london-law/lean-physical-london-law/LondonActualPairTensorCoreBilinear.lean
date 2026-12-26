import LondonActualAtomicBilinearCore
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 23000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Pointwise actual pair-energy density of two separated compact
tensors: both atomic covariant forms factor against the untouched
spectator orbital. The kinetic terms use actual partial derivatives. -/
lemma london_pair_tensor_density_factor (b:OrthonormalBasis I ℝ E)
    (f g w z:E→ℝ)(hf:ContDiff ℝ 1 f)(hg:ContDiff ℝ 1 g)(hw:ContDiff ℝ 1 w)(hz:ContDiff ℝ 1 z)(p:E×E):
    londonEnergyDensity b (fun p:E×E=>f p.1*g p.2) (fun p:E×E=>w p.1*z p.2) p=
      londonAtomicBilinearDensity f w p.1*(g p.2*z p.2)+(f p.1*w p.1)*londonAtomicBilinearDensity g z p.2:=by
  unfold londonEnergyDensity londonAtomicBilinearDensity
  simp_rw [london_fderiv_tensor f g hf hg,london_fderiv_tensor w z hw hz]
  simp only [inner_zero_right,mul_zero,zero_mul,add_zero,zero_add]
  have hL:(∑j:I,(⟪londonAtomicGradient f p.1,b j⟫_ℝ*g p.2)*(⟪londonAtomicGradient w p.1,b j⟫_ℝ*z p.2))=
      ⟪londonAtomicGradient f p.1,londonAtomicGradient w p.1⟫_ℝ*(g p.2*z p.2):=by
    have H:∀j:I,(⟪londonAtomicGradient f p.1,b j⟫_ℝ*g p.2)*(⟪londonAtomicGradient w p.1,b j⟫_ℝ*z p.2)=
      (⟪londonAtomicGradient f p.1,b j⟫_ℝ*⟪b j,londonAtomicGradient w p.1⟫_ℝ)*(g p.2*z p.2):=by
      intro j; rw [real_inner_comm (b j) (londonAtomicGradient w p.1)];ring
    simp_rw [H]
    rw [←Finset.sum_mul,b.sum_inner_mul_inner]
  have hR:(∑j:I,(f p.1*⟪londonAtomicGradient g p.2,b j⟫_ℝ)*(w p.1*⟪londonAtomicGradient z p.2,b j⟫_ℝ))=
      (f p.1*w p.1)*⟪londonAtomicGradient g p.2,londonAtomicGradient z p.2⟫_ℝ:=by
    have H:∀j:I,(f p.1*⟪londonAtomicGradient g p.2,b j⟫_ℝ)*(w p.1*⟪londonAtomicGradient z p.2,b j⟫_ℝ)=
      (f p.1*w p.1)*(⟪londonAtomicGradient g p.2,b j⟫_ℝ*⟪b j,londonAtomicGradient z p.2⟫_ℝ):=by
      intro j;rw [real_inner_comm (b j) (londonAtomicGradient z p.2)];ring
    simp_rw [H]
    rw [←Finset.mul_sum,b.sum_inner_mul_inner]
  rw [hL,hR]
  ring

lemma london_atomic_literal_l2_inner (f g:E→ℝ)(hf:ContDiff ℝ 1 f)(hg:ContDiff ℝ 1 g)
    (hF:HasCompactSupport f)(hG:HasCompactSupport g):
    (∫x:E,f x*g x ∂μ)=⟪(londonAtomicLiteralGraph μ f hf hF).1,(londonAtomicLiteralGraph μ g hg hG).1⟫_ℝ:=by
  rw [L2.inner_def]
  have hfM:MemLp f 2 μ:=hf.continuous.memLp_of_hasCompactSupport hF
  have hgM:MemLp g 2 μ:=hg.continuous.memLp_of_hasCompactSupport hG
  apply integral_congr_ae
  filter_upwards [hfM.coeFn_toLp,hgM.coeFn_toLp] with p h1 h2
  change _=⟪hfM.toLp f p,hgM.toLp g p⟫_ℝ
  rw [h1,h2,RCLike.inner_apply,RCLike.conj_to_real,mul_comm]

/-- Exact canonical physical pair-energy inner product of two
literal compact odd tensor modes. Both atomic Coulomb energies
and spectator mass integrals are the actual measures. -/
theorem actual_london_compact_odd_pair_tensor_bilinear (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (f g w z:E→ℝ)(hf:ContDiff ℝ 1 f)(hg:ContDiff ℝ 1 g)(hw:ContDiff ℝ 1 w)(hz:ContDiff ℝ 1 z)
    (hF:HasCompactSupport f)(hG:HasCompactSupport g)(hW:HasCompactSupport w)(hZ:HasCompactSupport z)
    (r s r' s':ℝ)(hr:0≤r)(hr':0≤r')
    (hSf:∀x:E,r≤‖x‖→f x=0)(hSg:∀x:E,s≤‖x‖→g x=0)
    (hSw:∀x:E,r'≤‖x‖→w x=0)(hSz:∀x:E,s'≤‖x‖→z x=0)
    (hOf:∀x:E,f (-x)= -f x)(hOg:∀x:E,g (-x)= -g x)
    (hOw:∀x:E,w (-x)= -w x)(hOz:∀x:E,z (-x)= -z x):
    let P:LondonOddH μ hDim b:=londonActualCompactEnergyEmbed (londonCompactAtomicTensor f g hf hg r s hr hSf hSg hOf hOg)
    let Q:LondonOddH μ hDim b:=londonActualCompactEnergyEmbed (londonCompactAtomicTensor w z hw hz r' s' hr' hSw hSz hOw hOz)
    let F:=londonAtomicLiteralGraph μ f hf hF
    let G:=londonAtomicLiteralGraph μ g hg hG
    let U:=londonAtomicLiteralGraph μ w hw hW
    let V:=londonAtomicLiteralGraph μ z hz hZ
    ⟪P,Q⟫_ℝ=londonAtomicUnperturbedBilinear μ F U*⟪G.1,V.1⟫_ℝ+
      ⟪F.1,U.1⟫_ℝ*londonAtomicUnperturbedBilinear μ G V:=by
  intro P Q F G U V
  let p:LondonEnergyCarrier μ hDim b:=⟨london_compact_pair_to_core (londonCompactAtomicTensor f g hf hg r s hr hSf hSg hOf hOg)⟩
  let q:LondonEnergyCarrier μ hDim b:=⟨london_compact_pair_to_core (londonCompactAtomicTensor w z hw hz r' s' hr' hSw hSz hOw hOz)⟩
  change ⟪londonEnergyCompletionEmbed p,londonEnergyCompletionEmbed q⟫_ℝ=_
  rw [londonEnergyCompletionEmbed.inner_map_map]
  change (∫x:E×E,londonEnergyDensity b (fun p:E×E=>f p.1*g p.2) (fun p:E×E=>w p.1*z p.2) x ∂μ.prod μ)=_
  simp_rw [london_pair_tensor_density_factor b f g w z hf hg hw hz]
  have H1:=actual_london_atomic_bilinear_core μ hDim b f w hf hw hF hW
  have H2:=actual_london_atomic_bilinear_core μ hDim b g z hg hz hG hZ
  have hfw:Integrable (fun x:E=>f x*w x) μ:=
    (hf.continuous.memLp_of_hasCompactSupport hF:MemLp f 2 μ).integrable_mul (hw.continuous.memLp_of_hasCompactSupport hW:MemLp w 2 μ)
  have hgz:Integrable (fun x:E=>g x*z x) μ:=
    (hg.continuous.memLp_of_hasCompactSupport hG:MemLp g 2 μ).integrable_mul (hz.continuous.memLp_of_hasCompactSupport hZ:MemLp z 2 μ)
  rw [integral_add (H1.1.mul_prod hgz) (hfw.mul_prod H2.1)]
  rw [integral_prod_mul (londonAtomicBilinearDensity f w) (fun x:E=>g x*z x),
      integral_prod_mul (fun x:E=>f x*w x) (londonAtomicBilinearDensity g z),H1.2,H2.2,
      london_atomic_literal_l2_inner μ g z hg hz hG hZ,london_atomic_literal_l2_inner μ f w hf hw hF hW]
#print axioms actual_london_compact_odd_pair_tensor_bilinear
end
end LondonLower
