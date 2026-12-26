import NativeFockR154
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure ι n):=physical_sector_measure_haar n
local instance (n:ℕ):(physicalSectorMeasure ι n).Regular:=physical_sector_measure_regular n

theorem physical_sector_graph_distributional_readout {q n:ℕ}(g:PhysicalSectorGraph ι q n)
    (hg:g∈physicalSectorKineticDomain ι q n)(j:ι×Fin 3)(L:ComplexSpinTensor ι q→L[ℝ]ℝ):
    londonWeakDirectional (physicalSectorMeasure ι n) (electronicDirection j.1 (physBasis j.2),0)
      (physicalReadoutLp L g.1) (physicalReadoutLp L (g.2 j)) :=
  (actual_weak_scalar_graph_distributional _ _ _ _).mp (physical_sector_graph_weak_readout g hg j L)

theorem physical_sector_graph_readout_unique {q n:ℕ}(g h:PhysicalSectorGraph ι q n)
    (hg:g∈physicalSectorKineticDomain ι q n)(hh:h∈physicalSectorKineticDomain ι q n)(he:g.1=h.1)
    (j:ι×Fin 3)(L:ComplexSpinTensor ι q→L[ℝ]ℝ):
    physicalReadoutLp L (g.2 j)=physicalReadoutLp L (h.2 j) := by
  have ha:=physical_sector_graph_weak_readout g hg j L
  rw [he] at ha
  exact physical_weak_scalar_derivative_unique _ _ _ _ _ ha (physical_sector_graph_weak_readout h hh j L)

def physicalSpinReReadout {q:ℕ}(s:ι→Fin q):ComplexSpinTensor ι q→L[ℝ]ℝ:=
  (EuclideanSpace.proj s).comp spinReCLM
def physicalSpinImReadout {q:ℕ}(s:ι→Fin q):ComplexSpinTensor ι q→L[ℝ]ℝ:=
  (EuclideanSpace.proj s).comp spinImCLM

theorem physical_spin_re_readout_apply {q:ℕ}(s:ι→Fin q)(x:ComplexSpinTensor ι q):physicalSpinReReadout s x=(x s).re:=rfl
theorem physical_spin_im_readout_apply {q:ℕ}(s:ι→Fin q)(x:ComplexSpinTensor ι q):physicalSpinImReadout s x=(x s).im:=rfl

/-- The actual completed electronic kinetic graph has a unique derivative
for each physical L² wavefunction; no ghost jet survives. -/
theorem physical_sector_graph_unique_derivatives {q n:ℕ}(g h:PhysicalSectorGraph ι q n)
    (hg:g∈physicalSectorKineticDomain ι q n)(hh:h∈physicalSectorKineticDomain ι q n)(he:g.1=h.1):g=h := by
  apply Prod.ext he
  funext j
  let μ:=physicalSectorMeasure ι n
  have hR(s:ι→Fin q):∀ᵐ p ∂μ,((g.2 j) p s).re=((h.2 j) p s).re:=by
    let L:=physicalSpinReReadout s
    have heR:=physical_sector_graph_readout_unique g h hg hh he j L
    filter_upwards [ContinuousLinearMap.coeFn_compLpL L (g.2 j),ContinuousLinearMap.coeFn_compLpL L (h.2 j)] with p h1 h2
    change physicalReadoutLp L (g.2 j) p=L (g.2 j p) at h1
    change physicalReadoutLp L (h.2 j) p=L (h.2 j p) at h2
    rw [heR,h2] at h1
    exact h1.symm
  have hI(s:ι→Fin q):∀ᵐ p ∂μ,((g.2 j) p s).im=((h.2 j) p s).im:=by
    let L:=physicalSpinImReadout s
    have heI:=physical_sector_graph_readout_unique g h hg hh he j L
    filter_upwards [ContinuousLinearMap.coeFn_compLpL L (g.2 j),ContinuousLinearMap.coeFn_compLpL L (h.2 j)] with p h1 h2
    change physicalReadoutLp L (g.2 j) p=L (g.2 j p) at h1
    change physicalReadoutLp L (h.2 j) p=L (h.2 j p) at h2
    rw [heI,h2] at h1
    exact h1.symm
  have hRA:∀ᵐ p ∂μ,∀ s:ι→Fin q,((g.2 j) p s).re=((h.2 j) p s).re:=ae_all_iff.mpr hR
  have hIA:∀ᵐ p ∂μ,∀ s:ι→Fin q,((g.2 j) p s).im=((h.2 j) p s).im:=ae_all_iff.mpr hI
  apply Lp.ext
  filter_upwards [hRA,hIA] with p hr hi
  ext s
  exact Complex.ext (hr s) (hi s)

theorem physical_fock_graph_unique_derivatives {q:ℕ}(g h:∀ n,PhysicalSectorGraph ι q n)
    (hg:g∈physicalFockFormDomain ι q)(hh:h∈physicalFockFormDomain ι q)
    (he:∀ n,(g n).1=(h n).1):g=h :=
  funext (fun n=>physical_sector_graph_unique_derivatives (g n) (h n) (hg.1 n) (hh.1 n) (he n))

end NeutralFrohlichFock
