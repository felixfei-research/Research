import LiebActualFiniteConfigurationVector
import LiebActualHarrimanRealState

/-! The manuscript's real normalized Harriman determinant is an
actual physical scalar approximation field. Strong value/jet limits
and literal compact-C1 approximants are inherited from the exact
normalized determinant, and its squared real value equals the
complex square by the actual centered phase reality identity. -/
set_option maxHeartbeats 3400000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal
namespace LiebFiniteSpinSewing
variable {N d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_cartesian_Harriman_real_value
    (a : ℝ→ℝ) (m : ℝ) (f : E→ℝ) (x : X) :
    (actualCartesianNormalizedHarriman a m N f x).im=0 := by
  rw [actual_cartesian_normalized_Harriman_matches]
  exact actual_harriman_phase_real _ _ _ _ _

theorem actual_cartesian_Harriman_real_sq
    (a : ℝ→ℝ) (m : ℝ) (f : E→ℝ) (x : X) :
    ((actualCartesianNormalizedHarriman a m N f x).re)^2=‖actualCartesianNormalizedHarriman a m N f x‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,actual_cartesian_Harriman_real_value]
  ring

theorem actual_cartesian_Harriman_normalized_compact_jet
    (a : ℝ→ℝ) (m : ℝ) (ha : Continuous a) (hI : Integrable (fun t=>(a t)^2))
    (f : E→ℝ) (df : Fin (d+1)→E→ℝ)
    (hf : Continuous f) (hdf : ∀ j,Continuous (df j))
    (hKf : HasCompactSupport f) (hKdf : ∀ j,HasCompactSupport (df j))
    (hDer : ∀ j z t,HasDerivAt (fun s=>f (j.insertNth s z)) (df j (j.insertNth t z)) t) :
    let A := actualCartesianNormalizedHarriman a m N f
    let B := actualCartesianNormalizedHarrimanJet a m N f df
    Continuous A ∧ (∀ i,Continuous (B i)) ∧ HasCompactSupport A ∧
      (∀ i,HasCompactSupport (B i)) ∧
      ∀ (i : I) Y z t,HasDerivAt (fun s=>A (i.1.insertNth (i.2.insertNth s z) Y))
        (B i (i.1.insertNth (i.2.insertNth t z) Y)) t := by
  let u := actualCartesianHarrimanOrbital a m (N+1) f
  let du (j : Fin (d+1)) (k : Fin (N+1)) := actualCartesianHarrimanOrbitalJet a m (N+1) f df k j
  let c := harrimanSlaterScale m N
  have hApp (k) := actual_cartesian_Harriman_orbital_compact_jet a m ha hI (N+1) f df k hf hdf hKf hKdf hDer
  change Continuous (fun x=>c*rawSlater u x) ∧
    (∀ i,Continuous (fun x=>c*actualConfigurationSlaterJet u du i x)) ∧
    HasCompactSupport (fun x=>c*rawSlater u x) ∧
    (∀ i,HasCompactSupport (fun x=>c*actualConfigurationSlaterJet u du i x)) ∧ _
  refine ⟨?_,fun i=>?_,?_,fun i=>?_,fun i Y z t=>?_⟩
  · exact continuous_const.mul (actual_column_slater_continuous (fun _ k=>u k) (fun _ k=>(hApp k).1))
  · apply continuous_const.mul
    unfold actualConfigurationSlaterJet changedColumnSlater
    apply actual_column_slater_continuous
    intro j k
    by_cases h:j=i.1
    · simpa [h] using (hApp k).2.1 i.2
    · simpa [h] using (hApp k).1
  · exact (actual_column_slater_compact_support (fun _ k=>u k) (fun _ k=>(hApp k).2.2.1)).mul_left
  · apply HasCompactSupport.mul_left
    unfold actualConfigurationSlaterJet changedColumnSlater
    apply actual_column_slater_compact_support
    intro j k
    by_cases h:j=i.1
    · simpa [h] using (hApp k).2.2.2.1 i.2
    · simpa [h] using (hApp k).2.2.1
  · have h := (actual_slater_any_particle_derivative i.1 u (fun s=>i.2.insertNth s z) t
      (fun k=>du i.2 k (i.2.insertNth t z)) Y (fun k=>(hApp k).2.2.2.2 i.2 z t)).const_mul c
    convert h using 1
    unfold actualCartesianNormalizedHarrimanJet actualConfigurationSlaterJet changedColumnSlater columnSlater
    congr 1
    congr 1
    ext k j
    simp only [Matrix.of_apply]
    by_cases he : j=i.1
    · subst j; simp [du]
    · simp [he,u]

def actualRealHarrimanConfigApprox
    (a da : ℝ→ℝ) (m : ℝ) (hm : 0<m) (ha : MemLp a 2) (hd : MemLp da 2)
    (hRep : HasACIntervalRepresentation a da)
    (F : ℕ→E→ℝ) (DF : ℕ→Fin (d+1)→E→ℝ) (f : E→ℝ) (df : Fin (d+1)→E→ℝ)
    (hF : ∀ l,Continuous (F l)) (hDF : ∀ l j,Continuous (DF l j))
    (hKF : ∀ l,HasCompactSupport (F l)) (hKDF : ∀ l j,HasCompactSupport (DF l j))
    (hDer : ∀ l j z t,HasDerivAt (fun s=>F l (j.insertNth s z)) (DF l j (j.insertNth t z)) t)
    (hfMeas : Measurable f) (hdfMeas : ∀ j,Measurable (df j)) (hf : MemLp f 2) (hdf : ∀ j,MemLp (df j) 2)
    (hS : Tendsto (fun l=>∫ x,(F l x-f x)^2) atTop (𝓝 0))
    (hSd : ∀ j,Tendsto (fun l=>∫ x,(DF l j x-df j x)^2) atTop (𝓝 0)) :
    ActualPhysicalConfigApprox N d ℝ := by
  let A := actualCartesianNormalizedHarriman a m N f
  let B := actualCartesianNormalizedHarrimanJet a m N f df
  let A' (l : ℕ) := actualCartesianNormalizedHarriman a m N (F l)
  let B' (l : ℕ) := actualCartesianNormalizedHarrimanJet a m N (F l) (DF l)
  have hAc := actual_AC_interval_representation_continuous a da hd hRep
  have hAI := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mp ha
  have hApp (l) := actual_cartesian_Harriman_normalized_compact_jet (N:=N) a m hAc hAI (F l) (DF l)
    (hF l) (hDF l) (hKF l) (hKDF l) (hDer l)
  have hMain := actual_cartesian_Harriman_normalized_compact_approx (N:=N) a da m hm ha hd hRep F DF f df
    hF hDF hKF hKDF hDer hfMeas hdfMeas hf hdf hS hSd
  have hAm (l) : MemLp (A' l) 2 := (hApp l).1.memLp_of_hasCompactSupport (hApp l).2.2.1
  have hBm (l i) : MemLp (B' l i) 2 := ((hApp l).2.1 i).memLp_of_hasCompactSupport ((hApp l).2.2.2.1 i)
  refine {
    value := fun x=>(A x).re
    jet := fun i x=>(B i x).re
    approx := fun l x=>(A' l x).re
    approxJet := fun l i x=>(B' l i x).re
    valueMem := (actual_complex_re_im_memLp volume A hMain.1).1
    jetMem := fun i=>(actual_complex_re_im_memLp volume (B i) (hMain.2.1 i)).1
    approxContinuous := fun l=>Complex.continuous_re.comp (hApp l).1
    approxJetContinuous := fun l i=>Complex.continuous_re.comp ((hApp l).2.1 i)
    approxCompact := fun l=>(hApp l).2.2.1.comp_left Complex.zero_re
    approxJetCompact := fun l i=>((hApp l).2.2.2.1 i).comp_left Complex.zero_re
    approxDerivative := fun l i Y z t=>Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hApp l).2.2.2.2 i Y z t)
    approxStrong := ?_
    approxJetStrong := ?_ }
  · simpa only [Real.norm_eq_abs,sq_abs] using (actual_complex_projection_L2_strong volume A' A hAm hMain.1 hMain.2.2.2.1).1
  · intro i
    simpa only [Real.norm_eq_abs,sq_abs] using (actual_complex_projection_L2_strong volume (fun l=>B' l i)
      (B i) (fun l=>hBm l i) (hMain.2.1 i) (hMain.2.2.2.2 i)).1

#print axioms actual_cartesian_Harriman_real_value
#print axioms actual_cartesian_Harriman_real_sq
#print axioms actual_cartesian_Harriman_normalized_compact_jet
#print axioms actualRealHarrimanConfigApprox
end LiebFiniteSpinSewing
