import LiebActualCountableHilbertJointContinuity
import LiebActualPhysicalLatticeRootContinuity

/-! Actual finite-head spatial tails for the genuine Cartesian
lattice filler. Uniformity accompanies any scales bounded below.
The actual weak cell mass and kinetic energy estimates transfer
the spatial tail integral to the countable determinant components. -/
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d N : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))

def actualPhysicalLatticeTailHead (d : ℕ) (a : ℝ) (k : ℕ) : Finset ℕ :=
  (actualLatticeTailHead (d+1) a k).map (actualLatticeEnumeration d).symm.toEmbedding

def actualPhysicalLatticeTailRegion (d : ℕ) (k : ℕ) : Set (Fin (d+1)→ℝ) :=
  {x | (k:ℝ)<‖actualCartesianEuclidean d x‖}

theorem actual_physical_lattice_tail_region_measurable (d : ℕ) (k : ℕ) :
    MeasurableSet (actualPhysicalLatticeTailRegion d k) :=
  measurableSet_lt measurable_const ((actualCartesianEuclidean d).continuous.norm.measurable)

theorem actual_physical_lattice_tail_region_escape (x : E) :
    ∀ᶠ k : ℕ in atTop,x∉actualPhysicalLatticeTailRegion d k := by
  exact actual_lattice_tail_region_escape (actualCartesianEuclidean d x)

theorem actual_physical_lattice_tail_support (a h : ℝ) (ha : 0<a) (hh : a≤h) (k i : ℕ)
    (hi : i∉actualPhysicalLatticeTailHead d a k) (x : E)
    (hx : x∉actualPhysicalLatticeTailRegion d k) :
    actualPhysicalLatticeEta h i x=0 ∧
      ∀ j,actualPhysicalLatticeEtaJet h i j x=0 := by
  let e := actualLatticeEnumeration d
  have hOut : e i∉actualLatticeTailHead (d+1) a k := by
    intro hz
    apply hi
    exact Finset.mem_map.mpr ⟨e i,hz,e.symm_apply_apply i⟩
  have h := actual_lattice_spatial_tail_support a h ha hh k (e i) hOut (actualCartesianEuclidean d x) hx
  refine ⟨h.1,fun j=>?_⟩
  unfold actualPhysicalLatticeEtaJet
  rw [h.2]
  rfl

def actualRootTailEnergy (F : ActualPhysicalRootApprox d) (k : ℕ) : ℝ :=
  (∫ x in actualPhysicalLatticeTailRegion d k,(F.f x)^2)+
    ∑ j,∫ x in actualPhysicalLatticeTailRegion d k,(F.df j x)^2

theorem actual_root_tail_energy_uniform
    (F : ℕ→ActualPhysicalRootApprox d) (F0 : ActualPhysicalRootApprox d)
    (hS : Tendsto (fun n=>∫ x,((F n).f x-F0.f x)^2) atTop (𝓝 0))
    (hSd : ∀ j,Tendsto (fun n=>∫ x,((F n).df j x-F0.df j x)^2) atTop (𝓝 0)) :
    ∀ ε>0,∃ k,∀ᶠ n in atTop,actualRootTailEnergy (F n) k<ε ∧ actualRootTailEnergy F0 k<ε := by
  let S := actualPhysicalLatticeTailRegion d
  have hSm := actual_physical_lattice_tail_region_measurable d
  have hEsc : ∀ᵐ x ∂(volume : Measure E),∀ᶠ k in atTop,x∉S k :=
    Filter.Eventually.of_forall actual_physical_lattice_tail_region_escape
  have hM n := (memLp_two_iff_integrable_sq ((F n).fMem).aestronglyMeasurable).mp (F n).fMem
  have hM0 := (memLp_two_iff_integrable_sq F0.fMem.aestronglyMeasurable).mp F0.fMem
  have hD n j := (memLp_two_iff_integrable_sq ((F n).dfMem j).aestronglyMeasurable).mp ((F n).dfMem j)
  have hD0 j := (memLp_two_iff_integrable_sq (F0.dfMem j).aestronglyMeasurable).mp (F0.dfMem j)
  have hT0 : Tendsto (actualRootTailEnergy F0) atTop (𝓝 0) := by
    have h1 := actual_spatial_tail_integral_vanish volume S hSm hEsc F0.f
      (by simpa only [Real.norm_eq_abs,sq_abs] using hM0)
    have h2 j := actual_spatial_tail_integral_vanish volume S hSm hEsc (F0.df j)
      (by simpa only [Real.norm_eq_abs,sq_abs] using hD0 j)
    simpa only [actualRootTailEnergy,Real.norm_eq_abs,sq_abs,Finset.sum_const_zero,add_zero] using
      h1.add (tendsto_finset_sum Finset.univ (fun j _=>h2 j))
  have hDiffM n : Integrable (fun x=>((F n).f x-F0.f x)^2) := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm (((F n).fMem).sub F0.fMem).aestronglyMeasurable).mp (((F n).fMem).sub F0.fMem)
  have hDiffD n j : Integrable (fun x=>((F n).df j x-F0.df j x)^2) := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm (((F n).dfMem j).sub (F0.dfMem j)).aestronglyMeasurable).mp (((F n).dfMem j).sub (F0.dfMem j))
  have hOne (u v : E→ℝ) (hu : Integrable (fun x=>(u x)^2)) (hv : Integrable (fun x=>(v x)^2))
      (hD : Integrable (fun x=>(u x-v x)^2)) (k : ℕ) :
      (∫ x in S k,(u x)^2)≤2*(∫ x,(u x-v x)^2)+2*(∫ x in S k,(v x)^2) := by
    have h := integral_mono (μ:=volume.restrict (S k)) hu.restrict
      ((hD.const_mul 2).add (hv.const_mul 2)).restrict (fun x=>by change (u x)^2≤2*(u x-v x)^2+2*(v x)^2; nlinarith [sq_nonneg (u x-2*v x)])
    change (∫ x in S k,(u x)^2)≤∫ x in S k,2*(u x-v x)^2+2*(v x)^2 at h
    rw [integral_add (hD.const_mul 2).restrict (hv.const_mul 2).restrict,integral_const_mul,integral_const_mul] at h
    have hD' := setIntegral_le_integral (s:=S k) hD (Filter.Eventually.of_forall fun x=>sq_nonneg (u x-v x))
    linarith only [h,hD']
  have hE (n k : ℕ) : actualRootTailEnergy (F n) k≤
      2*((∫ x,((F n).f x-F0.f x)^2)+∑ j,∫ x,((F n).df j x-F0.df j x)^2)+2*actualRootTailEnergy F0 k := by
    have h1 := hOne (F n).f F0.f (hM n) hM0 (hDiffM n) k
    have h2 := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hOne ((F n).df j) (F0.df j) (hD n j) (hD0 j) (hDiffD n j) k)
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at h2
    unfold actualRootTailEnergy
    linarith only [h1,h2]
  have hDlim : Tendsto (fun n=>(∫ x,((F n).f x-F0.f x)^2)+∑ j,∫ x,((F n).df j x-F0.df j x)^2) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero,add_zero] using hS.add (tendsto_finset_sum Finset.univ (fun j _=>hSd j))
  intro ε hε
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp (hT0.eventually (Iio_mem_nhds (show 0<ε/4 by positivity)))
  refine ⟨k,?_⟩
  filter_upwards [hDlim.eventually (Iio_mem_nhds (show 0<ε/4 by positivity))] with n hn
  exact ⟨by linarith only [hE n k,hn,hk k le_rfl],by linarith only [hk k le_rfl,hε]⟩

#print axioms actual_physical_lattice_tail_region_measurable
#print axioms actual_physical_lattice_tail_region_escape
#print axioms actual_physical_lattice_tail_support
#print axioms actual_root_tail_energy_uniform
end LiebFiniteSpinSewing
