import LiebActualStrongMultiCoordinateSlices

/-! The true scalar-coordinate slices with all other retained
coordinates frozen. Compactness of the physical smooth approximants
passes to slices, and the common Fubini subsequence supplies a genuine
one-coordinate marginal AC derivative for almost every retained tuple. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X] [T2Space X]

theorem actual_compact_product_field_slice (F : Z×X→V) (hK : HasCompactSupport F) (z : Z) :
    HasCompactSupport (fun x=>F (z,x)) := by
  have hC : IsCompact (Prod.snd '' tsupport F) := hK.isCompact.image continuous_snd
  apply hC.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hC.isClosed
  intro x hx
  exact ⟨(z,x),subset_closure hx,rfl⟩

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
variable [MeasurableSpace Z]
variable (μ : Measure Z) (ν : Measure Y) [SFinite μ] [SFinite ν] [IsFiniteMeasureOnCompacts ν]

def actualMultiRootDensity (f : Z×(ℝ×Y)→V) (z : Z) (t : ℝ) :=
  Real.sqrt (∫ y,‖f (z,(t,y))‖^2 ∂ν)
def actualMultiRootDensityJet (f d : Z×(ℝ×Y)→V) (z : Z) (t : ℝ) :=
  (actualMultiRootDensity ν f z t)⁻¹*(∫ y,inner ℝ (f (z,(t,y))) (d (z,(t,y))) ∂ν)

theorem actual_multi_coordinate_marginal_ae_AC
    (F D : ℕ→Z×(ℝ×Y)→V) (f d : Z×(ℝ×Y)→V)
    (hF : ∀ n,Continuous (F n)) (hD : ∀ n,Continuous (D n))
    (hKF : ∀ n,HasCompactSupport (F n)) (hKD : ∀ n,HasCompactSupport (D n))
    (hFM : ∀ n,MemLp (F n) 2 (μ.prod ((volume : Measure ℝ).prod ν)))
    (hDM : ∀ n,MemLp (D n) 2 (μ.prod ((volume : Measure ℝ).prod ν)))
    (hDer : ∀ n z t y,HasDerivAt (fun s=>F n (z,(s,y))) (D n (z,(t,y))) t)
    (hf : MemLp f 2 (μ.prod ((volume : Measure ℝ).prod ν)))
    (hd : MemLp d 2 (μ.prod ((volume : Measure ℝ).prod ν)))
    (hS : Tendsto (fun n=>∫ p,‖F n p-f p‖^2 ∂μ.prod ((volume : Measure ℝ).prod ν)) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ p,‖D n p-d p‖^2 ∂μ.prod ((volume : Measure ℝ).prod ν)) atTop (𝓝 0)) :
    ∀ᵐ z ∂μ,∃ a : ℝ→ℝ,(∀ t,0≤a t) ∧ Continuous a ∧ MemLp a 2 ∧
      MemLp (actualMultiRootDensityJet ν f d z) 2 ∧
      a=ᵐ[volume] actualMultiRootDensity ν f z ∧
      HasACIntervalRepresentation a (actualMultiRootDensityJet ν f d z) ∧
      (∫ t,(a t)^2)=∫ p,‖f (z,p)‖^2 ∂(volume : Measure ℝ).prod ν ∧
      (∫ t,(actualMultiRootDensityJet ν f d z t)^2)≤∫ p,‖d (z,p)‖^2 ∂(volume : Measure ℝ).prod ν := by
  obtain ⟨ns,hns,hAe⟩ := actual_product_strong_two_jet_slice_subsequence μ ((volume : Measure ℝ).prod ν) F D f d hFM hDM hf hd hS hSd
  filter_upwards [hAe] with z hz
  rcases hz with ⟨hfz,hdz,hFz,hDz,hSz,hSdz⟩
  exact actual_Hilbert_wavefunction_marginal_sobolev ν
    (fun n p=>F (ns n) (z,p)) (fun n p=>D (ns n) (z,p)) (fun p=>f (z,p)) (fun p=>d (z,p))
    (fun n=>(hF (ns n)).comp (Continuous.prodMk_right z))
    (fun n=>(hD (ns n)).comp (Continuous.prodMk_right z))
    (fun n=>actual_compact_product_field_slice (F (ns n)) (hKF (ns n)) z)
    (fun n=>actual_compact_product_field_slice (D (ns n)) (hKD (ns n)) z)
    (fun n t y=>hDer (ns n) z t y) hfz hdz hSz hSdz

#print axioms actual_compact_product_field_slice
#print axioms actual_multi_coordinate_marginal_ae_AC
end LiebFiniteSpinSewing

