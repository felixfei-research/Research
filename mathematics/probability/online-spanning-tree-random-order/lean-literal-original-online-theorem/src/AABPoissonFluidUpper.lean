import AABPoissonUniformPath
import AABActualRobustODE
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 500000
attribute [local irreducible] poissonCoordinateScore strictMarkedHistory actualPoissonVirtualReplay poissonThresholdPolicy poissonPhysicalCoordinateFlux
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance {n : ℕ} : MeasurableSpace (Option (Fin n)) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem poissonIdealControlledFlux_eq_dynamics {K : ℕ} (z : State K) (θ : Rates K) (i : Fin K) :
    poissonIdealControlledFlux z θ i = dynamics z θ i := by
  unfold poissonIdealControlledFlux dynamics drift qOf gOf
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  rfl

def poissonStatePath {n : ℕ} (K : ℕ) (A : PoissonVirtualRule n)
    (s : PoissonRectangleSample (CheapPhysicalOffer n)) (t : ℝ) : State K :=
  virtualState (actualPoissonVirtualReplay K A (strictMarkedHistory Prod.fst s.2 t)) K

def poissonRateRemainder (n K : ℕ) (M : ℝ) : ℝ :=
  (Fintype.card (ActiveType K):ℝ)*(((K:ℝ)+1/2)/(n:ℝ)*M*2)

theorem poissonStatePath_measurable {n : ℕ} (K : ℕ) (A : PoissonVirtualRule n)
    (hA : TapeMeasurablePoissonRule A) (s : PoissonRectangleSample (CheapPhysicalOffer n)) :
    Measurable (poissonStatePath K A s) := by
  have hp : Measurable (fun t : ℝ => (t,s.2)) := measurable_id.prodMk measurable_const
  have H : Measurable (fun t : ℝ => actualPoissonVirtualReplay K A (strictMarkedHistory Prod.fst s.2 t)) := by
    simpa only [Function.comp_def] using (actualPoissonVirtualReplay_measurable (k:=s.1) K A hA).comp hp
  have hs : Measurable (fun p : VirtualPartition n => virtualState p K) := measurable_of_finite _
  unfold poissonStatePath
  simpa only [Function.comp_def] using hs.comp H

attribute [local irreducible] dynamics feasible virtualState poissonVirtualNoise

theorem poisson_threshold_path_residual {n K : ℕ} (hn : 2≤n) (hK : 1≤K)
    {h M ε : ℝ} (hh : 0<h) (hM : 0<M) (hε : 0≤ε)
    (θ : ℝ→Rates K) (hθ : isControl M θ)
    (s : PoissonRectangleSample (CheapPhysicalOffer n))
    (hnoise : ∀ t∈Icc 0 h, ∀ i : Fin K, ‖poissonVirtualNoise h M
      (poissonThresholdPolicy (n:=n) (fun j t => θ t j)) i s t‖≤ε)
    (a : ℝ) (ha : a ∈ Icc 0 h) :
    let v : ℝ→State K := poissonStatePath K (poissonThresholdPolicy (n:=n) (fun j t => θ t j)) s
    ‖v a - (initial K + ∫ t in 0..a,dynamics (v t) (θ t))‖ ≤ ε+h*poissonRateRemainder n K M := by
  let A : PoissonVirtualRule n := poissonThresholdPolicy (n:=n) (fun j t => θ t j)
  let v : ℝ→State K := poissonStatePath K A s
  have hθj (j : ActiveType K) : Measurable (fun t : ℝ => θ t j) := (measurable_pi_apply j).comp hθ.1
  have hA : TapeMeasurablePoissonRule A := poissonThresholdPolicy_measurable (n:=n) (fun j t => θ t j) hθj
  have hv : Measurable v := poissonStatePath_measurable K A hA s
  have hf (t : ℝ) : feasible (v t) := by
    change feasible (virtualState (actualPoissonVirtualReplay K A (strictMarkedHistory Prod.fst s.2 t)) K)
    exact virtualState_feasible K (actualPoissonVirtualReplay K A (strictMarkedHistory Prod.fst s.2 t)) (by omega)
  let R := poissonRateRemainder n K M
  have hR : 0≤R := by dsimp [R,poissonRateRemainder]; positivity
  obtain ⟨_,_,B,_,_,_,hB,_⟩ := uniform_control_model K M
  have hm : Measurable (fun t => dynamics (v t) (θ t)) :=
    (joint_dynamics_smooth K).continuous.measurable.comp (hv.prodMk hθ.1)
  have hi : IntervalIntegrable (fun t => dynamics (v t) (θ t)) volume 0 a :=
    bounded_interval_integrable_vector hm.stronglyMeasurable ha.1
      (fun t _ => hB (v t,θ t) ⟨hf t,hθ.2 t⟩)
  change ‖v a - (initial K + ∫ t in 0..a,dynamics (v t) (θ t))‖≤ε+h*R
  rw [pi_norm_le_iff_of_nonneg (by positivity : 0≤ε+h*poissonRateRemainder n K M)]
  intro i
  let f t := poissonPhysicalCoordinateFlux A i M t (strictMarkedHistory Prod.fst s.2 t)
  let g t := dynamics (v t) (θ t) i
  have hif : IntervalIntegrable f volume 0 a :=
    bounded_interval_integrable_vector (poissonPhysicalFlux_time_measurable A hA i M s.2).stronglyMeasurable ha.1
      (fun t _ => poissonPhysicalFlux_time_bound (by omega) hK A i hM.le _ t)
  have hig : IntervalIntegrable g volume 0 a :=
    bounded_interval_integrable_vector ((continuous_apply i).measurable.comp hm).stronglyMeasurable ha.1
      (fun t _ => (norm_le_pi_norm (dynamics (v t) (θ t)) i).trans (hB (v t,θ t) ⟨hf t,hθ.2 t⟩))
  have hfg (t : ℝ) : ‖f t-g t‖≤R := by
    have H := poissonThreshold_flux_ideal_error (n:=n) (K:=K) (by omega) hK
      (fun j v => θ v j) i (t:=t) (M:=M) (fun j => (hθ.2 t).1 j) (fun j => (hθ.2 t).2 j)
      (strictMarkedHistory Prod.fst s.2 t) (fun z hz => by
        rw [strictMarkedHistory] at hz
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
        exact (Finset.mem_filter.mp hj).2)
    rw [poissonIdealControlledFlux_eq_dynamics] at H
    exact H
  have hE := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a:=0) (b:=a) (f:=fun t => f t-g t) (C:=R) (ae_of_all volume (fun t _ => hfg t))
  rw [intervalIntegral.integral_sub hif hig,sub_zero,abs_of_nonneg ha.1] at hE
  let L := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin K => ℝ) i
  have hP := L.intervalIntegral_comp_comm hi
  change (∫ t in 0..a,g t) = (∫ t in 0..a,dynamics (v t) (θ t)) i at hP
  have hN : poissonVirtualNoise h M A i s a = v a i-initial K i-(∫ t in 0..a,f t) := by
    rw [poissonVirtualNoise_integral hn hh hM A hA i s ha,virtualState_initial_exact K (by omega)]
    rfl
  change ‖v a i - (initial K i + (∫ t in 0..a,dynamics (v t) (θ t)) i)‖≤_
  rw [← hP,show v a i - (initial K i + ∫ t in 0..a,g t) =
    poissonVirtualNoise h M A i s a + ((∫ t in 0..a,f t) - ∫ t in 0..a,g t) by rw [hN]; abel]
  exact (norm_add_le _ _).trans (add_le_add (hnoise a ha i) (hE.trans (by
    simpa only [mul_comm R] using mul_le_mul_of_nonneg_left ha.2 hR)))

#print axioms poisson_threshold_path_residual
end AABFluid
