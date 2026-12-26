import LondonActualSmoothCompactL2Density
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 20000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {μ:Measure E} [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]
variable {hDim:Module.finrank ℝ E=3}{b:OrthonormalBasis I ℝ E}

def londonCoreDirection (b:OrthonormalBasis I ℝ E)(j:I)(side:Bool):E×E:=if side then (b j,0) else (0,b j)

lemma london_core_dir_memLp (f:LondonEnergyCarrier μ hDim b)(j:I)(side:Bool):
    MemLp (fun p:E×E=>fderiv ℝ f.core.val p (londonCoreDirection b j side)) 2 (μ.prod μ):=by
  cases side
  · exact (london_core_gradient_memLp f.core j).2
  · exact (london_core_gradient_memLp f.core j).1

def londonCoreDirL2 (f:LondonEnergyCarrier μ hDim b)(j:I)(side:Bool):Lp ℝ 2 (μ.prod μ):=
  (london_core_dir_memLp f j side).toLp _

lemma london_core_dir_norm_sq (f:LondonEnergyCarrier μ hDim b)(j:I)(side:Bool):
    ‖londonCoreDirL2 f j side‖^2=∫p:E×E,(fderiv ℝ f.core.val p (londonCoreDirection b j side))^2 ∂μ.prod μ:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  unfold londonCoreDirL2
  apply integral_congr_ae
  filter_upwards [(london_core_dir_memLp f j side).coeFn_toLp] with p hp
  rw [hp,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

lemma london_core_dir_norm_bound (f:LondonEnergyCarrier μ hDim b)(j:I)(side:Bool):
    ‖londonCoreDirL2 f j side‖≤2*‖f‖:=by
  have hI:=london_core_kinetic_integrable f.core
  have hPoint:∀p:E×E,(fderiv ℝ f.core.val p (londonCoreDirection b j side))^2≤londonCoreKineticDensity f.core p:=by
    intro p
    unfold londonCoreKineticDensity
    cases side
    · change (fderiv ℝ f.core.val p (0,b j))^2≤_
      have H:(fderiv ℝ f.core.val p (0,b j))^2≤∑k:I,(fderiv ℝ f.core.val p (0,b k))^2:=Finset.single_le_sum (f:=fun k:I=>(fderiv ℝ f.core.val p (0,b k))^2) (fun k _=>sq_nonneg _) (Finset.mem_univ j)
      exact H.trans (le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _=>sq_nonneg _)))
    · change (fderiv ℝ f.core.val p (b j,0))^2≤_
      have H:(fderiv ℝ f.core.val p (b j,0))^2≤∑k:I,(fderiv ℝ f.core.val p (b k,0))^2:=Finset.single_le_sum (f:=fun k:I=>(fderiv ℝ f.core.val p (b k,0))^2) (fun k _=>sq_nonneg _) (Finset.mem_univ j)
      exact H.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _=>sq_nonneg _)))
  have H:=integral_mono (london_core_dir_memLp f j side).integrable_sq hI hPoint
  change _≤londonCoreKinetic f.core at H
  rw [←london_core_dir_norm_sq] at H
  have HH: (1/4:ℝ)*londonCoreKinetic f.core+(1/2:ℝ)*londonCoreMass f.core≤‖f‖^2:=by
    rw [london_core_norm_sq];exact (actual_london_odd_core_h1_energy_equivalence f.core).1
  have hN:0≤londonCoreMass f.core:=(actual_london_core_kinetic_potential_identity f.core).2.2.1
  have h0:0≤‖londonCoreDirL2 f j side‖:=norm_nonneg _
  have h1:0≤‖f‖:=norm_nonneg _
  nlinarith only [H,HH,hN,h0,h1]

def londonCoreDirL2Linear (j:I)(side:Bool):LondonEnergyCarrier μ hDim b→ₗ[ℝ] Lp ℝ 2 (μ.prod μ) where
  toFun:=fun f=>londonCoreDirL2 f j side
  map_add':=by
    intro f g
    have h:∀p:E×E,fderiv ℝ (f+g).core.val p (londonCoreDirection b j side)=fderiv ℝ f.core.val p (londonCoreDirection b j side)+fderiv ℝ g.core.val p (londonCoreDirection b j side):=by
      intro p
      have H:HasFDerivAt (f+g).core.val (fderiv ℝ f.core.val p+fderiv ℝ g.core.val p) p:=
        (((london_core_smooth f.core).differentiable (by norm_num) p).hasFDerivAt.add ((london_core_smooth g.core).differentiable (by norm_num) p).hasFDerivAt)
      rw [H.fderiv,ContinuousLinearMap.add_apply]
    apply Lp.ext
    unfold londonCoreDirL2
    filter_upwards [(london_core_dir_memLp (f+g) j side).coeFn_toLp,(london_core_dir_memLp f j side).coeFn_toLp,
      (london_core_dir_memLp g j side).coeFn_toLp,Lp.coeFn_add ((london_core_dir_memLp f j side).toLp _) ((london_core_dir_memLp g j side).toLp _)] with p hp hf hg hS
    rw [hp,hS,Pi.add_apply,hf,hg,h]
  map_smul':=by
    intro a f
    have h:∀p:E×E,fderiv ℝ (a•f).core.val p (londonCoreDirection b j side)=a*fderiv ℝ f.core.val p (londonCoreDirection b j side):=by
      intro p
      have H:HasFDerivAt (a•f).core.val (a•fderiv ℝ f.core.val p) p:=((london_core_smooth f.core).differentiable (by norm_num) p).hasFDerivAt.const_smul a
      rw [H.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul]
    apply Lp.ext
    unfold londonCoreDirL2
    filter_upwards [(london_core_dir_memLp (a•f) j side).coeFn_toLp,(london_core_dir_memLp f j side).coeFn_toLp,Lp.coeFn_smul a ((london_core_dir_memLp f j side).toLp _)] with p hp hf hS
    rw [hp,RingHom.id_apply,hS,Pi.smul_apply,hf,h,smul_eq_mul]

def londonCoreDirL2Continuous (j:I)(side:Bool):LondonEnergyCarrier μ hDim b→L[ℝ] Lp ℝ 2 (μ.prod μ):=
  (londonCoreDirL2Linear (μ:=μ) (hDim:=hDim) (b:=b) j side).mkContinuous 2 (fun f=>london_core_dir_norm_bound f j side)

def londonEnergyDirL2 (j:I)(side:Bool):LondonActualEnergyHilbert μ hDim b→L[ℝ] Lp ℝ 2 (μ.prod μ):=
  let D:LondonEnergyCarrier μ hDim b→L[ℝ] Lp ℝ 2 (μ.prod μ):=londonCoreDirL2Continuous j side
  let e:LondonEnergyCarrier μ hDim b→L[ℝ] LondonActualEnergyHilbert μ hDim b:=Completion.toComplL
  have hDense:DenseRange e:=Completion.denseRange_coe
  have hIso:IsUniformInducing e:=(Completion.toComplₗᵢ (𝕜:=ℝ) (E:=LondonEnergyCarrier μ hDim b)).isometry.isUniformInducing
  D.extend e hDense hIso

lemma london_energy_dir_readout_core (f:LondonEnergyCarrier μ hDim b)(j:I)(side:Bool):
    londonEnergyDirL2 j side (londonEnergyCompletionEmbed f)=londonCoreDirL2 f j side:=by
  let e:LondonEnergyCarrier μ hDim b→L[ℝ] LondonActualEnergyHilbert μ hDim b:=Completion.toComplL
  have hDense:DenseRange e:=Completion.denseRange_coe
  have hIso:IsUniformInducing e:=(Completion.toComplₗᵢ (𝕜:=ℝ) (E:=LondonEnergyCarrier μ hDim b)).isometry.isUniformInducing
  exact ContinuousLinearMap.extend_eq (londonCoreDirL2Continuous (μ:=μ) (hDim:=hDim) (b:=b) j side) e hDense hIso f

lemma london_l2_inner_readout_real {f g:E×E→ℝ}(hf:MemLp f 2 (μ.prod μ))(hg:MemLp g 2 (μ.prod μ)):
    ⟪hf.toLp f,hg.toLp g⟫_ℝ=∫p:E×E,f p*g p ∂μ.prod μ:=by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with p hp hq
  rw [hp,hq];simp [RCLike.inner_apply,mul_comm]

lemma london_compact_test_memLp (φ:E×E→ℝ)(hφ:ContDiff ℝ 1 φ)(hSupp:HasCompactSupport φ)(v:E×E):
    MemLp φ 2 (μ.prod μ) ∧ MemLp (fun p:E×E=>fderiv ℝ φ p v) 2 (μ.prod μ):=
  ⟨hφ.continuous.memLp_of_hasCompactSupport hSupp,
   ((hφ.continuous_fderiv le_rfl).clm_apply continuous_const).memLp_of_hasCompactSupport (hSupp.fderiv_apply ℝ v)⟩

/-- Actual distributional integration by parts persists throughout
completed physical energy space. Derivative readouts are the actual
weak derivatives, not independent coordinates in an abstract H. -/
theorem actual_london_energy_weak_derivative (j:I)(side:Bool)(φ:E×E→ℝ)(hφ:ContDiff ℝ 1 φ)(hSupp:HasCompactSupport φ)
    (u:LondonActualEnergyHilbert μ hDim b):
    let T:=london_compact_test_memLp (μ:=μ) φ hφ hSupp (londonCoreDirection b j side)
    ⟪T.1.toLp φ,londonEnergyDirL2 j side u⟫_ℝ=
      - ⟪T.2.toLp (fun p=>fderiv ℝ φ p (londonCoreDirection b j side)),londonEnergyL2Embedding u⟫_ℝ:=by
  intro T
  let d:LondonActualEnergyHilbert μ hDim b→L[ℝ] Lp ℝ 2 (μ.prod μ):=londonEnergyDirL2 j side
  let L:LondonActualEnergyHilbert μ hDim b→L[ℝ] Lp ℝ 2 (μ.prod μ):=londonEnergyL2Embedding
  let e:LondonEnergyCarrier μ hDim b→ₗᵢ[ℝ] LondonActualEnergyHilbert μ hDim b:=londonEnergyCompletionEmbed
  let φ0:=T.1.toLp φ
  let φ1:=T.2.toLp (fun p=>fderiv ℝ φ p (londonCoreDirection b j side))
  have hDense:DenseRange e:=Completion.denseRange_coe
  have hClosed:IsClosed {v:LondonActualEnergyHilbert μ hDim b|⟪φ0,d v⟫_ℝ= -⟪φ1,L v⟫_ℝ}:=
    isClosed_eq (continuous_const.inner d.continuous) (continuous_const.inner L.continuous).neg
  change ⟪φ0,d u⟫_ℝ= -⟪φ1,L u⟫_ℝ
  refine hDense.induction_on u hClosed (fun f=>?_)
  rw [show d (e f)=londonCoreDirL2 f j side from london_energy_dir_readout_core f j side,
      show L (e f)=londonCoreL2 f from london_energy_l2_embedding_core f]
  unfold φ0 φ1 londonCoreDirL2 londonCoreL2
  rw [london_l2_inner_readout_real,london_l2_inner_readout_real]
  let v:=londonCoreDirection b j side
  have h1:Integrable (fun x:E×E=>fderiv ℝ φ x v*f.core.val x) (μ.prod μ):=T.2.integrable_mul (london_core_mass_memLp f.core)
  have h2:Integrable (fun x:E×E=>φ x*fderiv ℝ f.core.val x v) (μ.prod μ):=T.1.integrable_mul (london_core_dir_memLp f j side)
  have h3:Integrable (fun x:E×E=>φ x*f.core.val x) (μ.prod μ):=T.1.integrable_mul (london_core_mass_memLp f.core)
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3 (hφ.differentiable (by norm_num)) ((london_core_smooth f.core).differentiable (by norm_num))

#print axioms actual_london_energy_weak_derivative
end
end LondonLower
