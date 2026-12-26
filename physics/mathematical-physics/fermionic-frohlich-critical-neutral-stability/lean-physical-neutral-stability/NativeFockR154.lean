import NativeFockR153
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT

section Scalar
variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][MeasurableSpace X][BorelSpace X][FiniteDimensional ℝ X]
variable (μ:Measure X)[Measure.IsAddHaarMeasure μ]

theorem physical_scalar_toLp_inner (f g:X→ℝ)(hf:MemLp f 2 μ)(hg:MemLp g 2 μ):
    inner ℝ (hf.toLp f) (hg.toLp g)=∫ x,f x*g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x h1 h2
  rw [h1,h2]
  simp [RCLike.inner_apply,mul_comm]

theorem physical_smooth_scalar_weak_graph (v:X)(f:X→ℝ)(hf:ContDiff ℝ 1 f)(hc:HasCompactSupport f):
    physicalWeakScalarGraph μ v (physicalScalarTestLp μ f hf hc) (physicalScalarJetLp μ f hf hc v) := by
  intro h hh hC
  unfold physicalScalarTestLp physicalScalarJetLp
  rw [physical_scalar_toLp_inner,physical_scalar_toLp_inner]
  have hf2:MemLp f 2 μ:=hf.continuous.memLp_of_hasCompactSupport hc
  have hh2:MemLp h 2 μ:=hh.continuous.memLp_of_hasCompactSupport hC
  have hfd:MemLp (fun x=>fderiv ℝ f x v) 2 μ:=((hf.continuous_fderiv le_rfl).clm_apply continuous_const).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have hhd:MemLp (fun x=>fderiv ℝ h x v) 2 μ:=((hh.continuous_fderiv le_rfl).clm_apply continuous_const).memLp_of_hasCompactSupport (hC.fderiv_apply ℝ v)
  have H:=integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hfd.integrable_mul hh2) (hf2.integrable_mul hhd) (hf2.integrable_mul hh2)
    (hf.differentiable le_rfl) (hh.differentiable le_rfl)
  linarith only [H]
end Scalar

variable {ι:Type*}[Fintype ι][DecidableEq ι]

theorem physical_sector_measure_volume (ι:Type*)[Fintype ι](n:ℕ):
    physicalSectorMeasure ι n=volume := by
  unfold physicalSectorMeasure ν
  rw [particleVolume_eq_volume,particleVolume_eq_volume,Measure.volume_eq_prod]
theorem physical_sector_measure_haar (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure ι n):=by
  unfold physicalSectorMeasure ν
  rw [particleVolume_eq_volume,particleVolume_eq_volume,volume_pi,volume_pi]
  exact Measure.prod.instIsAddHaarMeasure (Measure.pi (fun _ : ι=>(volume:Measure PhysSpace))) (Measure.pi (fun _ : Fin n=>(volume:Measure PhysSpace)))
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure ι n):=physical_sector_measure_haar n
theorem physical_sector_measure_regular (n:ℕ): (physicalSectorMeasure ι n).Regular := by
  letI : IsFiniteMeasureOnCompacts (physicalSectorMeasure ι n) := by
    unfold physicalSectorMeasure ν
    rw [particleVolume_eq_volume,particleVolume_eq_volume]
    exact Measure.prod.instIsFiniteMeasureOnCompacts _ _
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
local instance (n:ℕ): (physicalSectorMeasure ι n).Regular :=physical_sector_measure_regular n

def physicalReadoutLp {q n:ℕ}(L:ComplexSpinTensor ι q→L[ℝ]ℝ):
    PhysicalSectorL2 ι q n→L[ℝ]Lp ℝ 2 (physicalSectorMeasure ι n):=
  ContinuousLinearMap.compLpL 2 (physicalSectorMeasure ι n) L

theorem physical_readout_graph_weak_core {q n:ℕ}(F:PhysicalSectorTest ι q n)(j:ι×Fin 3)(L:ComplexSpinTensor ι q→L[ℝ]ℝ):
    physicalWeakScalarGraph (physicalSectorMeasure ι n) (electronicDirection j.1 (physBasis j.2),0)
      (physicalReadoutLp L F.graph.1) (physicalReadoutLp L (F.graph.2 j)) := by
  let μ:=physicalSectorMeasure ι n
  let f:=L∘F.value
  let v:=(electronicDirection j.1 (physBasis j.2),(0:Sector n))
  have hf:ContDiff ℝ 1 f:=L.contDiff.comp F.smooth
  have hc:HasCompactSupport f:=F.compact.comp_left L.map_zero
  have hA:physicalReadoutLp L F.graph.1=physicalScalarTestLp μ f hf hc := by
    apply Lp.ext
    unfold physicalReadoutLp
    filter_upwards [ContinuousLinearMap.coeFn_compLpL L F.graph.1,(physical_sector_test_memLp F).1.coeFn_toLp,
      (hf.continuous.memLp_of_hasCompactSupport hc).coeFn_toLp] with p h1 h2 h3
    change F.graph.1 p=F.value p at h2
    change physicalScalarTestLp μ f hf hc p=f p at h3
    rw [h1,h2,h3]
    rfl
  have hj(p:(ι→PhysSpace)×Sector n): fderiv ℝ f p v=L (F.jet j p):=by
    unfold f PhysicalSectorTest.jet v
    rw [fderiv_comp p L.differentiableAt (F.smooth.differentiable le_rfl p),L.fderiv,ContinuousLinearMap.comp_apply]
  have hB:physicalReadoutLp L (F.graph.2 j)=physicalScalarJetLp μ f hf hc v := by
    apply Lp.ext
    unfold physicalReadoutLp
    filter_upwards [ContinuousLinearMap.coeFn_compLpL L (F.graph.2 j),((physical_sector_test_memLp F).2 j).coeFn_toLp,
      (((hf.continuous_fderiv le_rfl).clm_apply continuous_const).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ v)).coeFn_toLp] with p h1 h2 h3
    change F.graph.2 j p=F.jet j p at h2
    change physicalScalarJetLp μ f hf hc v p=fderiv ℝ f p v at h3
    rw [h1,h2,h3,hj]
  rw [hA,hB]
  exact physical_smooth_scalar_weak_graph μ v f hf hc

/-- Every actual completed sector graph derivative is the distributional
derivative of the wavefunction in every real continuous linear
readout. No arbitrary extra slope coordinate can enter the closure. -/
theorem physical_sector_graph_weak_readout {q n:ℕ}(g:PhysicalSectorGraph ι q n)
    (hg:g∈physicalSectorKineticDomain ι q n)(j:ι×Fin 3)(L:ComplexSpinTensor ι q→L[ℝ]ℝ):
    physicalWeakScalarGraph (physicalSectorMeasure ι n) (electronicDirection j.1 (physBasis j.2),0)
      (physicalReadoutLp L g.1) (physicalReadoutLp L (g.2 j)) := by
  intro f hf hc
  let μ:=physicalSectorMeasure ι n
  let v:=(electronicDirection j.1 (physBasis j.2),(0:Sector n))
  let φ:=physicalScalarTestLp μ f hf hc
  let dφ:=physicalScalarJetLp μ f hf hc v
  let T:Set (PhysicalSectorGraph ι q n):={g|inner ℝ (physicalReadoutLp L (g.2 j)) φ+inner ℝ (physicalReadoutLp L g.1) dφ=0}
  have h1:Continuous (fun g:PhysicalSectorGraph ι q n=>physicalReadoutLp L (g.2 j)):=
    (physicalReadoutLp L).continuous.comp ((continuous_apply j).comp continuous_snd)
  have h2:Continuous (fun g:PhysicalSectorGraph ι q n=>physicalReadoutLp L g.1):=
    (physicalReadoutLp L).continuous.comp continuous_fst
  have hC:IsClosed T:=isClosed_eq ((h1.inner continuous_const).add (h2.inner continuous_const)) continuous_const
  have hSub:Set.range (PhysicalSectorTest.graph (ι:=ι) (q:=q) (n:=n))⊆T:=by
    intro u hu
    obtain ⟨F,rfl⟩:=hu
    exact physical_readout_graph_weak_core F j L f hf hc
  exact closure_minimal hSub hC hg

end NeutralFrohlichFock
