import LiebActualConfigurationHilbertNorm

/-! Genuine finite Euclidean Hilbert vectors of physical scalar
states and every coordinate jet. A finite family of actual compact-C1
approximation sequences can be assembled using exact square-sum
integrals; no norms on fictitious coefficient vectors are assumed. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d M : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "H" => (EuclideanSpace ℝ (Fin M))

def actualFiniteConfigVector (v : Fin M→X→ℝ) (x : X) : H :=
  WithLp.toLp 2 (fun k=>v k x)

theorem actual_finite_config_vector_sq (v : Fin M→X→ℝ) (x : X) :
    ‖actualFiniteConfigVector v x‖^2=∑ k,(v k x)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [actualFiniteConfigVector,Real.norm_eq_abs]

theorem actual_finite_config_vector_memLp (v : Fin M→X→ℝ)
    (hv : ∀ k,MemLp (v k) 2) :
    MemLp (actualFiniteConfigVector v) 2 := by
  have hM : AEStronglyMeasurable (actualFiniteConfigVector v) volume := by
    have hm : AEMeasurable (fun x k=>v k x) volume :=
      aemeasurable_pi_lambda (fun x k=>v k x) (fun k=>(hv k).aestronglyMeasurable.aemeasurable)
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin M=>ℝ)).measurable.comp_aemeasurable hm).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hM).mpr
  simp_rw [actual_finite_config_vector_sq]
  exact integrable_finset_sum _ fun k _=>(memLp_two_iff_integrable_sq (hv k).aestronglyMeasurable).mp (hv k)

theorem actual_finite_config_vector_L2_strong (V : ℕ→Fin M→X→ℝ) (v : Fin M→X→ℝ)
    (hV : ∀ l k,MemLp (V l k) 2) (hv : ∀ k,MemLp (v k) 2)
    (hS : ∀ k,Tendsto (fun l=>∫ x,(V l k x-v k x)^2) atTop (𝓝 0)) :
    Tendsto (fun l=>∫ x,‖actualFiniteConfigVector (V l) x-actualFiniteConfigVector v x‖^2) atTop (𝓝 0) := by
  have hEq (l : ℕ) (x : X) : ‖actualFiniteConfigVector (V l) x-actualFiniteConfigVector v x‖^2=
      ∑ k,(V l k x-v k x)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [PiLp.sub_apply,actualFiniteConfigVector,Real.norm_eq_abs]
  have hInt (l) : (∫ x,‖actualFiniteConfigVector (V l) x-actualFiniteConfigVector v x‖^2)=
      ∑ k,∫ x,(V l k x-v k x)^2 := by
    simp_rw [hEq]
    exact integral_finset_sum _ fun k _=>(memLp_two_iff_integrable_sq ((hV l k).sub (hv k)).aestronglyMeasurable).mp
      ((hV l k).sub (hv k))
  simp_rw [hInt]
  simpa using tendsto_finset_sum Finset.univ (fun k _=>hS k)

theorem actual_finite_config_vector_continuous (v : Fin M→X→ℝ)
    (hv : ∀ k,Continuous (v k)) : Continuous (actualFiniteConfigVector v) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin M=>ℝ)).comp (continuous_pi hv)

theorem actual_finite_config_vector_compact (v : Fin M→X→ℝ)
    (hv : ∀ k,HasCompactSupport (v k)) : HasCompactSupport (actualFiniteConfigVector v) := by
  classical
  let K := ⋃ k,tsupport (v k)
  have hK : IsCompact K := isCompact_iUnion fun k=>(hv k).isCompact
  apply HasCompactSupport.intro hK
  intro x hx
  apply PiLp.ext
  intro k
  have h : x∉tsupport (v k) := fun h=>hx (mem_iUnion.mpr ⟨k,h⟩)
  have h0 : v k x=0 := by by_contra hn; exact h (subset_closure hn)
  simpa [actualFiniteConfigVector] using h0

theorem actual_finite_config_vector_derivative (v w : Fin M→X→ℝ)
    (i : I) (Y : Fin N→E) (z : Fin d→ℝ) (t : ℝ)
    (hd : ∀ k,HasDerivAt (fun s=>v k (i.1.insertNth (i.2.insertNth s z) Y))
      (w k (i.1.insertNth (i.2.insertNth t z) Y)) t) :
    HasDerivAt (fun s=>actualFiniteConfigVector v (i.1.insertNth (i.2.insertNth s z) Y))
      (actualFiniteConfigVector w (i.1.insertNth (i.2.insertNth t z) Y)) t := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M=>ℝ)).symm
  have h : HasDerivAt (fun s k=>v k (i.1.insertNth (i.2.insertNth s z) Y))
      (fun k=>w k (i.1.insertNth (i.2.insertNth t z) Y)) t := hasDerivAt_pi.mpr hd
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

def actualFiniteConfigApprox (F : Fin M→ActualPhysicalConfigApprox N d ℝ) : ActualPhysicalConfigApprox N d H where
  value := actualFiniteConfigVector (fun k=>(F k).value)
  jet := fun i=>actualFiniteConfigVector (fun k=>(F k).jet i)
  approx := fun l=>actualFiniteConfigVector (fun k=>(F k).approx l)
  approxJet := fun l i=>actualFiniteConfigVector (fun k=>(F k).approxJet l i)
  valueMem := actual_finite_config_vector_memLp _ (fun k=>(F k).valueMem)
  jetMem := fun i=>actual_finite_config_vector_memLp _ (fun k=>(F k).jetMem i)
  approxContinuous := fun l=>actual_finite_config_vector_continuous _ (fun k=>(F k).approxContinuous l)
  approxJetContinuous := fun l i=>actual_finite_config_vector_continuous _ (fun k=>(F k).approxJetContinuous l i)
  approxCompact := fun l=>actual_finite_config_vector_compact _ (fun k=>(F k).approxCompact l)
  approxJetCompact := fun l i=>actual_finite_config_vector_compact _ (fun k=>(F k).approxJetCompact l i)
  approxDerivative := fun l i Y z t=>actual_finite_config_vector_derivative _ _ i Y z t (fun k=>(F k).approxDerivative l i Y z t)
  approxStrong := actual_finite_config_vector_L2_strong _ _
    (fun l k=>((F k).approxContinuous l).memLp_of_hasCompactSupport ((F k).approxCompact l))
    (fun k=>(F k).valueMem) (fun k=>by simpa only [Real.norm_eq_abs,sq_abs] using (F k).approxStrong)
  approxJetStrong := fun i=>actual_finite_config_vector_L2_strong _ _
    (fun l k=>((F k).approxJetContinuous l i).memLp_of_hasCompactSupport ((F k).approxJetCompact l i))
    (fun k=>(F k).jetMem i) (fun k=>by simpa only [Real.norm_eq_abs,sq_abs] using (F k).approxJetStrong i)

#print axioms actual_finite_config_vector_sq
#print axioms actual_finite_config_vector_memLp
#print axioms actual_finite_config_vector_L2_strong
#print axioms actual_finite_config_vector_continuous
#print axioms actual_finite_config_vector_compact
#print axioms actual_finite_config_vector_derivative
#print axioms actualFiniteConfigApprox
end LiebFiniteSpinSewing
