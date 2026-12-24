import LiebActualProductAELocality

/-! Full physical retained Euclidean coordinates and true compact
smooth Sobolev approximation data. The actual full L² wavefunction
fibres and every coordinate jet are genuine measurable L² fields. -/
set_option maxHeartbeats 2400000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
variable (ν : Measure Y) [SFinite ν] [IsFiniteMeasureOnCompacts ν]
local notation "E" => (Fin (n+1)→ℝ)
local notation "Z" => (Fin n→ℝ)

structure ActualFullSobolevField (ν : Measure Y) (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  value : (Fin (n+1)→ℝ)×Y→V
  jet : Fin (n+1)→(Fin (n+1)→ℝ)×Y→V
  approx : ℕ→(Fin (n+1)→ℝ)×Y→V
  approxJet : Fin (n+1)→ℕ→(Fin (n+1)→ℝ)×Y→V
  valueMem : MemLp value 2 ((volume : Measure (Fin (n+1)→ℝ)).prod ν)
  jetMem : ∀ j,MemLp (jet j) 2 ((volume : Measure (Fin (n+1)→ℝ)).prod ν)
  approxContinuous : ∀ k,Continuous (approx k)
  approxJetContinuous : ∀ j k,Continuous (approxJet j k)
  approxCompact : ∀ k,HasCompactSupport (approx k)
  approxJetCompact : ∀ j k,HasCompactSupport (approxJet j k)
  approxDerivative : ∀ j k z t y,HasDerivAt (fun s=>approx k (j.insertNth s z,y)) (approxJet j k (j.insertNth t z,y)) t
  approxStrong : Tendsto (fun k=>∫ p,‖approx k p-value p‖^2 ∂(volume : Measure (Fin (n+1)→ℝ)).prod ν) atTop (𝓝 0)
  approxJetStrong : ∀ j,Tendsto (fun k=>∫ p,‖approxJet j k p-jet j p‖^2 ∂(volume : Measure (Fin (n+1)→ℝ)).prod ν) atTop (𝓝 0)

def ActualFullSobolevField.fibre {ν : Measure Y} (F : ActualFullSobolevField ν n V) := actualHilbertFibreL2 ν F.value
def ActualFullSobolevField.fibreJet {ν : Measure Y} (F : ActualFullSobolevField ν n V) (j : Fin (n+1)) := actualHilbertFibreL2 ν (F.jet j)
def ActualFullSobolevField.rootDensity {ν : Measure Y} (F : ActualFullSobolevField ν n V) := actualFullRootDensity ν F.value
def ActualFullSobolevField.rootDensityJet {ν : Measure Y} (F : ActualFullSobolevField ν n V) (j : Fin (n+1)) := actualFullRootDensityJet ν F.value (F.jet j)

theorem actual_full_Sobolev_field_fibre_mem (F : ActualFullSobolevField ν n V) :
    MemLp F.fibre 2 ∧ ∀ j,MemLp (F.fibreJet j) 2 := by
  have hFM (k) : MemLp (F.approx k) 2 ((volume : Measure E).prod ν) :=
    (F.approxContinuous k).memLp_of_hasCompactSupport (F.approxCompact k)
  have hDM (j k) : MemLp (F.approxJet j k) 2 ((volume : Measure E).prod ν) :=
    (F.approxJetContinuous j k).memLp_of_hasCompactSupport (F.approxJetCompact j k)
  refine ⟨(actual_Hilbert_fibre_L2_strong_approximation volume ν F.approx F.value hFM F.valueMem
    (fun n=>(actual_compact_Hilbert_product_wavefield_fibre_continuous ν (F.approx n) (F.approxContinuous n) (F.approxCompact n)).aestronglyMeasurable)
    F.approxStrong).1,fun j=>?_⟩
  exact (actual_Hilbert_fibre_L2_strong_approximation volume ν (F.approxJet j) (F.jet j) (hDM j) (F.jetMem j)
    (fun n=>(actual_compact_Hilbert_product_wavefield_fibre_continuous ν (F.approxJet j n) (F.approxJetContinuous j n) (F.approxJetCompact j n)).aestronglyMeasurable)
    (F.approxJetStrong j)).1

theorem actual_full_Sobolev_field_weak_graph (F : ActualFullSobolevField ν n V) :
    MemLp F.rootDensity 2 ∧ (∀ j,MemLp (F.rootDensityJet j) 2) ∧
    (∫ x,(F.rootDensity x)^2)=∫ p,‖F.value p‖^2 ∂(volume : Measure E).prod ν ∧
    (∑ j,∫ x,(F.rootDensityJet j x)^2)≤∑ j,∫ p,‖F.jet j p‖^2 ∂(volume : Measure E).prod ν ∧
      ActualScalarWeakPair volume (fun φ : ActualScalarSmoothTest E=>φ.value)
        (fun j φ x=>fderiv ℝ φ.value x (Pi.single (M:=fun _ : Fin (n+1)=>ℝ) j 1)) F.rootDensity F.rootDensityJet :=
  actual_full_root_marginal_sobolev_weak_graph ν F.approx F.approxJet F.value F.jet
    F.approxContinuous F.approxJetContinuous F.approxCompact F.approxJetCompact F.approxDerivative
    F.valueMem F.jetMem F.approxStrong F.approxJetStrong

theorem actual_full_Sobolev_field_marginal_fibre (F : ActualFullSobolevField ν n V) (j : Fin (n+1)) :
    F.rootDensity=ᵐ[volume] (fun x=>‖F.fibre x‖) ∧
      F.rootDensityJet j=ᵐ[volume] (fun x=>inner ℝ (actualHilbertDirection (F.fibre x)) (F.fibreJet j x)) := by
  constructor
  · filter_upwards [actual_Hilbert_fibre_L2_ae volume ν F.value F.valueMem] with x hx
    change Real.sqrt (∫ y,‖F.value (x,y)‖^2 ∂ν)=‖actualHilbertFibreL2 ν F.value x‖
    rw [←actual_Hilbert_fibre_L2_norm ν F.value x hx,Real.sqrt_sq (norm_nonneg _)]
  · filter_upwards [actual_Hilbert_fibre_L2_ae volume ν F.value F.valueMem,actual_Hilbert_fibre_L2_ae volume ν (F.jet j) (F.jetMem j)] with x hx hy
    have hI : inner ℝ (F.fibre x) (F.fibreJet j x)=∫ y,inner ℝ (F.value (x,y)) (F.jet j (x,y)) ∂ν := by
      simp only [ActualFullSobolevField.fibre,ActualFullSobolevField.fibreJet,actualHilbertFibreL2,dif_pos hx,dif_pos hy,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hx.coeFn_toLp,hy.coeFn_toLp] with y h1 h2
      rw [h1,h2]
    rw [ActualFullSobolevField.rootDensityJet,actualFullRootDensityJet,actualFullRootDensity,actualHilbertDirection,real_inner_smul_left,hI,
      ←actual_Hilbert_fibre_L2_norm ν F.value x hx,Real.sqrt_sq (norm_nonneg _)]
    rfl

#print axioms actual_full_Sobolev_field_fibre_mem
#print axioms actual_full_Sobolev_field_weak_graph
#print axioms actual_full_Sobolev_field_marginal_fibre
end LiebFiniteSpinSewing

