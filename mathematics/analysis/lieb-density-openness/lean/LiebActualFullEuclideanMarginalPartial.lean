import LiebActualEuclideanCoordinateSplit

/-! All retained Euclidean coordinates, with their actual Lebesgue
volume and exact inserted-coordinate partial derivatives. The root of
the original full particle marginal has each true distributional
partial derivative and directional kinetic bound. -/
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
variable (ν : Measure Y) [SFinite ν] [IsFiniteMeasureOnCompacts ν]
local notation "E" => (Fin (n+1)→ℝ)
local notation "Z" => (Fin n→ℝ)

def actualFullRootDensity (f : E×Y→V) (x : E) :=
  Real.sqrt (∫ y,‖f (x,y)‖^2 ∂ν)
def actualFullRootDensityJet (f d : E×Y→V) (x : E) :=
  (actualFullRootDensity ν f x)⁻¹*(∫ y,inner ℝ (f (x,y)) (d (x,y)) ∂ν)

theorem actual_full_marginal_coordinate_weak_partial
    (j : Fin (n+1)) (F D : ℕ→E×Y→V) (f d : E×Y→V)
    (hF : ∀ n,Continuous (F n)) (hD : ∀ n,Continuous (D n))
    (hKF : ∀ n,HasCompactSupport (F n)) (hKD : ∀ n,HasCompactSupport (D n))
    (hDer : ∀ n z t y,HasDerivAt (fun s=>F n (j.insertNth s z,y)) (D n (j.insertNth t z,y)) t)
    (hf : MemLp f 2 ((volume : Measure E).prod ν)) (hd : MemLp d 2 ((volume : Measure E).prod ν))
    (hS : Tendsto (fun n=>∫ p,‖F n p-f p‖^2 ∂(volume : Measure E).prod ν) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ p,‖D n p-d p‖^2 ∂(volume : Measure E).prod ν) atTop (𝓝 0)) :
    MemLp (actualFullRootDensity ν f) 2 ∧ MemLp (actualFullRootDensityJet ν f d) 2 ∧
      (∫ x,(actualFullRootDensity ν f x)^2)=∫ p,‖f p‖^2 ∂(volume : Measure E).prod ν ∧
      (∫ x,(actualFullRootDensityJet ν f d x)^2)≤∫ p,‖d p‖^2 ∂(volume : Measure E).prod ν ∧
      ∀ φ ψ : E→ℝ,Continuous φ→Continuous ψ→HasCompactSupport φ→HasCompactSupport ψ→
        (∀ z t,HasDerivAt (fun s=>φ (j.insertNth s z)) (ψ (j.insertNth t z)) t)→
        (∫ x,ψ x*actualFullRootDensity ν f x)+(∫ x,φ x*actualFullRootDensityJet ν f d x)=0 := by
  let e := actualRetainedCoordinateSplit j
  let eF := actualFullCoordinateSplit (Y:=Y) j
  let F' (n : ℕ) := F n ∘ eF
  let D' (n : ℕ) := D n ∘ eF
  let f' := f ∘ eF
  let d' := d ∘ eF
  have hMP := actualFullCoordinateSplit_measure ν j
  have hMPe := actualRetainedCoordinateSplit_measure j
  have hFp (n) : Continuous (F' n) := (hF n).comp (actualFullCoordinateSplit_continuous j)
  have hDp (n) : Continuous (D' n) := (hD n).comp (actualFullCoordinateSplit_continuous j)
  have hKFp (n) : HasCompactSupport (F' n) := actual_coordinate_pullback_hasCompactSupport eF (actualFullCoordinateSplit_symm_continuous j) (F n) (hKF n)
  have hKDp (n) : HasCompactSupport (D' n) := actual_coordinate_pullback_hasCompactSupport eF (actualFullCoordinateSplit_symm_continuous j) (D n) (hKD n)
  have hDer' (n z t y) : HasDerivAt (fun s=>F' n (z,(s,y))) (D' n (z,(t,y))) t := by
    simp only [F',D',Function.comp_apply,eF,actualFullCoordinateSplit_apply]
    exact hDer n z t y
  have hfp := hf.comp_measurePreserving hMP
  have hdp := hd.comp_measurePreserving hMP
  have hSp : Tendsto (fun n=>∫ p,‖F' n p-f' p‖^2 ∂(volume : Measure Z).prod ((volume : Measure ℝ).prod ν)) atTop (𝓝 0) := by
    have hEq (n) := hMP.integral_comp eF.measurableEmbedding (fun p=>‖F n p-f p‖^2)
    exact hS.congr' (Eventually.of_forall (fun n=>(hEq n).symm))
  have hSdp : Tendsto (fun n=>∫ p,‖D' n p-d' p‖^2 ∂(volume : Measure Z).prod ((volume : Measure ℝ).prod ν)) atTop (𝓝 0) := by
    have hEq (n) := hMP.integral_comp eF.measurableEmbedding (fun p=>‖D n p-d p‖^2)
    exact hSd.congr' (Eventually.of_forall (fun n=>(hEq n).symm))
  obtain ⟨ha,hb,hMass,hKin⟩ := actual_multi_Marginal_memLp_mass_kinetic (volume : Measure Z) ν f' d' hfp hdp
  have haEq (p : Z×ℝ) : actualMultiRootDensity ν f' p.1 p.2=actualFullRootDensity ν f (e p) := by
    unfold actualMultiRootDensity actualFullRootDensity f'
    simp only [Function.comp_apply,eF,e,actualFullCoordinateSplit_apply,←actualRetainedCoordinateSplit_apply]
  have hbEq (p : Z×ℝ) : actualMultiRootDensityJet ν f' d' p.1 p.2=actualFullRootDensityJet ν f d (e p) := by
    unfold actualMultiRootDensityJet actualFullRootDensityJet f' d'
    simp only [Function.comp_apply,eF,e,actualFullCoordinateSplit_apply,←actualRetainedCoordinateSplit_apply]
    exact haEq p ▸ rfl
  have haM : MemLp (actualFullRootDensity ν f) 2 := by
    have h := ha.comp_measurePreserving (hMPe.symm e)
    convert h using 1
    ext x
    simp only [Function.comp_apply,haEq,e.apply_symm_apply]
  have hbM : MemLp (actualFullRootDensityJet ν f d) 2 := by
    have h := hb.comp_measurePreserving (hMPe.symm e)
    convert h using 1
    ext x
    simp only [Function.comp_apply,hbEq,e.apply_symm_apply]
  have hMass' : (∫ x,(actualFullRootDensity ν f x)^2)=∫ p,‖f p‖^2 ∂(volume : Measure E).prod ν := by
    simp_rw [haEq] at hMass
    change (∫ p,(actualFullRootDensity ν f (e p))^2 ∂(volume : Measure Z).prod (volume : Measure ℝ))=∫ p,‖f (eF p)‖^2 ∂(volume : Measure Z).prod ((volume : Measure ℝ).prod ν) at hMass
    rw [hMPe.integral_comp e.measurableEmbedding (fun x=>(actualFullRootDensity ν f x)^2),
      hMP.integral_comp eF.measurableEmbedding (fun p=>‖f p‖^2)] at hMass
    exact hMass
  have hKin' : (∫ x,(actualFullRootDensityJet ν f d x)^2)≤∫ p,‖d p‖^2 ∂(volume : Measure E).prod ν := by
    simp_rw [hbEq] at hKin
    change (∫ p,(actualFullRootDensityJet ν f d (e p))^2 ∂(volume : Measure Z).prod (volume : Measure ℝ))≤∫ p,‖d (eF p)‖^2 ∂(volume : Measure Z).prod ((volume : Measure ℝ).prod ν) at hKin
    rw [hMPe.integral_comp e.measurableEmbedding (fun x=>(actualFullRootDensityJet ν f d x)^2),
      hMP.integral_comp eF.measurableEmbedding (fun p=>‖d p‖^2)] at hKin
    exact hKin
  refine ⟨haM,hbM,hMass',hKin',?_⟩
  intro φ ψ hφ hψ hKφ hKψ hφD
  let φ' := φ ∘ e
  let ψ' := ψ ∘ e
  have hφD' (z t) : HasDerivAt (fun s=>φ' (z,s)) (ψ' (z,t)) t := by
    simp only [φ',ψ',Function.comp_apply,e,actualRetainedCoordinateSplit_apply]
    exact hφD z t
  have h := actual_multi_coordinate_marginal_weak_partial ν (volume : Measure Z) F' D' f' d' hFp hDp hKFp hKDp hDer'
    hfp hdp hSp hSdp φ' ψ' (hφ.comp (actualRetainedCoordinateSplit_continuous j)) (hψ.comp (actualRetainedCoordinateSplit_continuous j))
    (actual_coordinate_pullback_hasCompactSupport e (actualRetainedCoordinateSplit_symm_continuous j) φ hKφ)
    (actual_coordinate_pullback_hasCompactSupport e (actualRetainedCoordinateSplit_symm_continuous j) ψ hKψ) hφD'
  simp_rw [haEq,hbEq,φ',ψ',Function.comp_apply] at h
  rw [hMPe.integral_comp e.measurableEmbedding (fun x=>ψ x*actualFullRootDensity ν f x),
    hMPe.integral_comp e.measurableEmbedding (fun x=>φ x*actualFullRootDensityJet ν f d x)] at h
  exact h

#print axioms actual_full_marginal_coordinate_weak_partial
end LiebFiniteSpinSewing

