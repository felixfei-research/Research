import LondonActualEnergyDerivativeEmbedding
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

lemma london_core_kinetic_l2_readout (f:LondonEnergyCarrier μ hDim b):
    londonCoreKinetic f.core=(∑j:I,‖londonCoreDirL2 f j true‖^2)+(∑j:I,‖londonCoreDirL2 f j false‖^2):=by
  have hL:∀j:I,Integrable (fun p:E×E=>(fderiv ℝ f.core.val p (b j,0))^2) (μ.prod μ):=fun j=>((london_core_gradient_memLp f.core j).1).integrable_sq
  have hR:∀j:I,Integrable (fun p:E×E=>(fderiv ℝ f.core.val p (0,b j))^2) (μ.prod μ):=fun j=>((london_core_gradient_memLp f.core j).2).integrable_sq
  unfold londonCoreKinetic londonCoreKineticDensity
  rw [integral_add (integrable_finset_sum _ (fun j _=>hL j)) (integrable_finset_sum _ (fun j _=>hR j)),integral_finset_sum _ (fun j _=>hL j),integral_finset_sum _ (fun j _=>hR j)]
  simp_rw [london_core_dir_norm_sq]
  rfl

/-- Both-sided genuine energy vs full physical squared H1 readouts
throughout the complete energy space. -/
theorem actual_london_completed_energy_H1_equivalence (u:LondonActualEnergyHilbert μ hDim b):
    let T:ℝ:=(∑j:I,‖londonEnergyDirL2 j true u‖^2)+(∑j:I,‖londonEnergyDirL2 j false u‖^2)
    let M:=‖londonEnergyL2Embedding u‖^2
    (1/4:ℝ)*T+(1/2:ℝ)*M≤‖u‖^2 ∧ ‖u‖^2≤(1/2:ℝ)*T+M:=by
  let T:=fun v:LondonActualEnergyHilbert μ hDim b=>(∑j:I,‖londonEnergyDirL2 j true v‖^2)+(∑j:I,‖londonEnergyDirL2 j false v‖^2)
  let M:=fun v:LondonActualEnergyHilbert μ hDim b=>‖londonEnergyL2Embedding v‖^2
  let e:LondonEnergyCarrier μ hDim b→ₗᵢ[ℝ] LondonActualEnergyHilbert μ hDim b:=londonEnergyCompletionEmbed
  have hDense:DenseRange e:=Completion.denseRange_coe
  have hTc:Continuous T:=(continuous_finset_sum _ (fun j _=>(londonEnergyDirL2 (μ:=μ) (hDim:=hDim) (b:=b) j true).continuous.norm.pow 2)).add
    (continuous_finset_sum _ (fun j _=>(londonEnergyDirL2 (μ:=μ) (hDim:=hDim) (b:=b) j false).continuous.norm.pow 2))
  have hMc:Continuous M:=(londonEnergyL2Embedding (μ:=μ) (hDim:=hDim) (b:=b)).continuous.norm.pow 2
  have hNc:Continuous (fun v:LondonActualEnergyHilbert μ hDim b=>‖v‖^2):=continuous_norm.pow 2
  have hClosed:IsClosed {v:LondonActualEnergyHilbert μ hDim b|(1/4:ℝ)*T v+(1/2:ℝ)*M v≤‖v‖^2 ∧ ‖v‖^2≤(1/2:ℝ)*T v+M v}:=
    (isClosed_le ((continuous_const.mul hTc).add (continuous_const.mul hMc)) hNc).inter
      (isClosed_le hNc ((continuous_const.mul hTc).add hMc))
  change (1/4:ℝ)*T u+(1/2:ℝ)*M u≤‖u‖^2 ∧ ‖u‖^2≤(1/2:ℝ)*T u+M u
  refine hDense.induction_on u hClosed (fun f=>?_)
  have HT:T (e f)=londonCoreKinetic f.core:=by
    unfold T
    simp_rw [show ∀j:I,∀side:Bool,londonEnergyDirL2 j side (e f)=londonCoreDirL2 f j side from fun j side=>london_energy_dir_readout_core f j side]
    exact (london_core_kinetic_l2_readout f).symm
  have HM:M (e f)=londonCoreMass f.core:=by
    unfold M londonCoreMass
    rw [show londonEnergyL2Embedding (e f)=londonCoreL2 f from london_energy_l2_embedding_core f,london_core_l2_norm_sq]
  rw [HT,HM,e.norm_map,london_core_norm_sq]
  exact actual_london_odd_core_h1_energy_equivalence f.core

lemma london_energy_dir_zero_of_l2_zero (u:LondonActualEnergyHilbert μ hDim b)(hu:londonEnergyL2Embedding u=0)(j:I)(side:Bool):londonEnergyDirL2 j side u=0:=by
  let D:=londonEnergyDirL2 j side u
  have hReg:(μ.prod μ).Regular:=inferInstance
  by_contra hD
  have hp:0<‖D‖:=norm_pos_iff.mpr hD
  obtain ⟨φ,hφ,hSupp,hφLp,hNear⟩:=actual_london_smooth_compact_L2_dense (μ.prod μ) D (‖D‖/2) (by positivity)
  have HH:=actual_london_energy_weak_derivative j side φ hφ hSupp u
  dsimp only at HH
  rw [hu,inner_zero_right,neg_zero] at HH
  have hOrth:⟪hφLp.toLp φ,D⟫_ℝ=0:=HH
  have h:=norm_sub_sq_real D (hφLp.toLp φ)
  rw [show ⟪D,hφLp.toLp φ⟫_ℝ=⟪hφLp.toLp φ,D⟫_ℝ from real_inner_comm _ _,hOrth] at h
  have H2:=pow_le_pow_left₀ (norm_nonneg _) hNear.le 2
  nlinarith only [h,H2,sq_nonneg ‖hφLp.toLp φ‖,sq_pos_of_pos hp]

/-- True closedness/closability gate: the actual continuous L² readout
from the completed physical Coulomb form is injective. No nonphysical
ghost vector can remain in the energy completion with zero wavefunction.
All its directional derivatives vanish by the proven weak identity and
actual compact smooth L² density, and norm equivalence forces zero energy. -/
theorem actual_london_energy_l2_embedding_injective:
    Function.Injective (londonEnergyL2Embedding (μ:=μ) (hDim:=hDim) (b:=b)):=by
  intro u v huv
  let z:=u-v
  have hZ:londonEnergyL2Embedding z=0:=by unfold z;rw [map_sub,huv,_root_.sub_self]
  have hGrad:∀j:I,∀side:Bool,londonEnergyDirL2 j side z=0:=fun j side=>london_energy_dir_zero_of_l2_zero z hZ j side
  have h:‖z‖^2≤0:=by
    have H:=(actual_london_completed_energy_H1_equivalence z).2
    simp [hGrad,hZ] at H
    rw [H,norm_zero];norm_num
  have h0:z=0:=norm_eq_zero.mp (by nlinarith only [h,norm_nonneg z])
  exact sub_eq_zero.mp h0

#print axioms actual_london_completed_energy_H1_equivalence
#print axioms actual_london_energy_l2_embedding_injective
end
end LondonLower
