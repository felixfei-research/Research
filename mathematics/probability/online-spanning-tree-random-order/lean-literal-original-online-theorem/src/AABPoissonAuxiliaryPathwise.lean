import AABPoissonFluidAdaptive
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 850000
attribute [local irreducible] actualPoissonVirtualReplay strictMarkedHistory poissonThresholdPolicy
  poissonVirtualNoise feasible running
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def poissonAuxFluxValue {n : ℕ} (K : ℕ) (h M A : ℝ) (D : PoissonVirtualRule n)
    (s : PoissonRectangleSample (CheapPhysicalOffer n)) : ℝ :=
  (∫ t in 0..h,poissonPhysicalPriceFlux K M t D (strictMarkedHistory Prod.fst s.2 t)) +
    terminal A (poissonStatePath K D s h)

theorem poissonAux_pathwise_lower (K : ℕ) (hK : 1≤K) {h M A : ℝ}
    (hh : 0<h) (hM : 0<M) (hA : 0≤A) :
    ∃ C : ℝ, 0≤C ∧ ∀ {n : ℕ} (hn : 2≤n) (D : PoissonVirtualRule n) (hD : TapeMeasurablePoissonRule D)
      (s : PoissonRectangleSample (CheapPhysicalOffer n)) {ε : ℝ} (hε : 0≤ε)
      (hnoise : ∀ t∈Icc 0 h, ∀ i : Fin K, ‖poissonVirtualNoise h M D i s t‖≤ε),
      continuousValue K h M A ≤ poissonAuxFluxValue K h M A D s + C*(ε+1/(n:ℝ)) := by
  obtain ⟨C₀,hC₀,H⟩ := robust_same_control_feasible_ode (K:=K) hh.le hM.le
  obtain ⟨_,L,_,B,_,hL,_,hB⟩ := uniform_control_model K M
  let N := (Fintype.card (ActiveType K):ℝ)
  let ℓ := (K:ℝ)+1/2
  let R := N*ℓ*M*2
  let E := N*ℓ*(M^2/2)
  let C := h*E + (h*(L:ℝ)+A*K)*C₀*(1+h*R)
  have hR : 0≤R := by dsimp [R,N,ℓ]; positivity
  have hE : 0≤E := by dsimp [E,N,ℓ]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro n hn D hD s ε hε hnoise
  let v := poissonStatePath K D s
  let c (t : ℝ) : Rates K := poissonAdaptiveControl M D (strictMarkedHistory Prod.fst s.2 t) t
  have hc : isControl M c := poissonAdaptive_path_isControl (by omega) hM.le D hD s
  have hv := poissonStatePath_measurable K D hD s
  have hf (t : ℝ) (_ : t∈Icc 0 h) : feasible (v t) := by
    change feasible (virtualState (actualPoissonVirtualReplay K D (strictMarkedHistory Prod.fst s.2 t)) K)
    exact virtualState_feasible K _ (by omega)
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hR' : poissonRateRemainder n K M=R/n := by unfold poissonRateRemainder R N ℓ; ring
  have hδ : 0≤ε+h*(R/n) := by positivity
  obtain ⟨z,hz,hnear⟩ := H c hc v hv hf _ hδ
    (fun t ht => by simpa only [hR'] using poisson_adaptive_path_residual hn hK hh hM hε D hD s hnoise t ht)
  have hmark (t : ℝ) (e : CompleteEdge n) :
      Measurable (fun w => poissonAcceptedMark (K:=K) D (strictMarkedHistory Prod.fst s.2 t) t e w) := by
    have hp : Measurable (fun w : ℝ => ((t,e,w),s.2)) :=
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)).prodMk measurable_const
    simpa only [Function.comp_def] using (poissonAcceptedMark_tape_measurable (K:=K) (k:=s.1) D hD).comp hp
  let f t := poissonPhysicalPriceFlux K M t D (strictMarkedHistory Prod.fst s.2 t)
  let g t := running (z t) (c t)
  have hif : IntervalIntegrable f volume 0 h :=
    bounded_interval_integrable_vector (poissonPhysicalPriceFlux_time_measurable K D hD M s.2).stronglyMeasurable hh.le
      (fun t _ => poissonPhysicalPriceFlux_time_bound (by omega) K D hM.le _ t)
  have hig : IntervalIntegrable g volume 0 h :=
    bounded_interval_integrable_vector
      ((joint_running_smooth K).continuous.measurable.comp
        (hz.continuous_path.measurable.prodMk hc.1)).stronglyMeasurable hh.le
      (fun t ht => by simpa [Real.norm_eq_abs] using hB (z t,c t) ⟨hz.feasible_path t ht,hc.2 t⟩)
  let δ := C₀*(ε+h*(R/n))
  have hδ' : 0≤δ := by unfold δ; positivity
  have hbound (t : ℝ) (ht : t∈Icc 0 h) : g t ≤ f t+E/n+(L:ℝ)*δ := by
    have hl := hL.norm_sub_le (x:=(z t,c t)) (y:=(v t,c t))
      ⟨hz.feasible_path t ht,hc.2 t⟩ ⟨hf t ht,hc.2 t⟩
    simp only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] at hl
    have hb : g t-running (v t) (c t)≤(L:ℝ)*δ := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      exact hl.trans (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hnear t ht) L.coe_nonneg)
    have hc0 := poissonAdaptive_price_ge_running (by omega : 0<n) hK hM.le D
      (strictMarkedHistory Prod.fst s.2 t) (hmark t)
    change running (v t) (c t) ≤ f t + N*(ℓ/(n:ℝ)*(M^2/2)) at hc0
    have heq : N*(ℓ/(n:ℝ)*(M^2/2))=E/n := by unfold E; ring
    rw [heq] at hc0
    linarith only [hb,hc0]
  have hI : (∫ t in 0..h,g t) ≤ ∫ t in 0..h,f t+(E/n+(L:ℝ)*δ) :=
    intervalIntegral.integral_mono_on hh.le hig (hif.add intervalIntegrable_const)
      (fun t ht => by simpa only [← add_assoc] using hbound t ht)
  rw [intervalIntegral.integral_add hif intervalIntegrable_const,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at hI
  have hT := terminal_cost_bound hA (z h) (v h)
    (show ‖z h-v h‖≤δ by rw [norm_sub_rev]; exact hnear h ⟨hh.le,le_rfl⟩)
  have hTerm := (le_abs_self _).trans hT
  have hb := (continuousCosts_valid K hh.le hM.le hA).2
  apply (csInf_le hb (show actualCost h A c z∈continuousCosts K h M A from ⟨c,z,hc,hz,rfl⟩)).trans
  unfold actualCost poissonAuxFluxValue
  change (∫ t in 0..h,g t)+terminal A (z h)≤(∫ t in 0..h,f t)+terminal A (v h)+C*(ε+1/(n:ℝ))
  have hmain : (∫ t in 0..h,g t)+terminal A (z h) ≤
      (∫ t in 0..h,f t)+terminal A (v h)+(h*(E/n)+(h*(L:ℝ)+A*K)*δ) := by
    nlinarith only [hI,hTerm]
  apply hmain.trans
  have hU : δ≤C₀*(1+h*R)*(ε+1/(n:ℝ)) := by
    dsimp [δ]
    have h1 : 0≤C₀*(h*R)*ε := by positivity
    have h2 : 0≤C₀/(n:ℝ) := by positivity
    simp only [div_eq_mul_inv] at *
    nlinarith only [h1,h2]
  have hW := mul_le_mul_of_nonneg_left hU (show 0≤h*(L:ℝ)+A*K by positivity)
  have hQ : 0≤h*E*ε := by positivity
  unfold C
  simp only [div_eq_mul_inv] at hW hQ ⊢
  nlinarith only [hW,hQ]

theorem poissonAux_threshold_pathwise_upper (K : ℕ) (hK : 1≤K) {h M A : ℝ}
    (hh : 0<h) (hM : 0<M) (hA : 0≤A) :
    ∃ C : ℝ, 0≤C ∧ ∀ {n : ℕ} (hn : 2≤n) (c : ℝ→Rates K) (hc : isControl M c)
      (z : ℝ→State K) (hz : Solution h c z)
      (s : PoissonRectangleSample (CheapPhysicalOffer n)) {ε : ℝ} (hε : 0≤ε)
      (hnoise : ∀ t∈Icc 0 h, ∀ i : Fin K,
        ‖poissonVirtualNoise h M (poissonThresholdPolicy (n:=n) (fun j t => c t j)) i s t‖≤ε),
      poissonAuxFluxValue K h M A (poissonThresholdPolicy (n:=n) (fun j t => c t j)) s ≤
        actualCost h A c z + C*(ε+1/(n:ℝ)) := by
  obtain ⟨C₀,hC₀,H⟩ := robust_same_control_feasible_ode (K:=K) hh.le hM.le
  obtain ⟨_,L,_,B,_,hL,_,hB⟩ := uniform_control_model K M
  let N := (Fintype.card (ActiveType K):ℝ)
  let ℓ := (K:ℝ)+1/2
  let R := N*ℓ*M*2
  let E := N*ℓ*(M^2/2)
  let C := h*E + (h*(L:ℝ)+A*K)*C₀*(1+h*R)
  have hR : 0≤R := by dsimp [R,N,ℓ]; positivity
  have hE : 0≤E := by dsimp [E,N,ℓ]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro n hn c hc z hz s ε hε hnoise
  let D := poissonThresholdPolicy (n:=n) (fun j t => c t j)
  have hD : TapeMeasurablePoissonRule D := poissonThresholdPolicy_measurable (n:=n) _
    (fun j => (measurable_pi_apply j).comp hc.1)
  let v := poissonStatePath K D s
  have hv := poissonStatePath_measurable K D hD s
  have hf (t : ℝ) (_ : t∈Icc 0 h) : feasible (v t) := by
    change feasible (virtualState (actualPoissonVirtualReplay K D (strictMarkedHistory Prod.fst s.2 t)) K)
    exact virtualState_feasible K _ (by omega)
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hR' : poissonRateRemainder n K M=R/n := by unfold poissonRateRemainder R N ℓ; ring
  have hδ : 0≤ε+h*(R/n) := by positivity
  obtain ⟨w,hw,hnear'⟩ := H c hc v hv hf _ hδ
    (fun t ht => by simpa only [hR'] using poisson_threshold_path_residual hn hK hh hM hε c hc s hnoise t ht)
  have hzw := actual_control_solution_unique hh.le hc hz hw
  have hnear (t : ℝ) (ht : t∈Icc 0 h) : ‖v t-z t‖≤C₀*(ε+h*(R/n)) := by
    rw [hzw ht]
    exact hnear' t ht
  let f t := poissonPhysicalPriceFlux K M t D (strictMarkedHistory Prod.fst s.2 t)
  let g t := running (z t) (c t)
  have hif : IntervalIntegrable f volume 0 h :=
    bounded_interval_integrable_vector (poissonPhysicalPriceFlux_time_measurable K D hD M s.2).stronglyMeasurable hh.le
      (fun t _ => poissonPhysicalPriceFlux_time_bound (by omega) K D hM.le _ t)
  have hig : IntervalIntegrable g volume 0 h :=
    bounded_interval_integrable_vector
      ((joint_running_smooth K).continuous.measurable.comp
        (hz.continuous_path.measurable.prodMk hc.1)).stronglyMeasurable hh.le
      (fun t ht => by simpa [Real.norm_eq_abs] using hB (z t,c t) ⟨hz.feasible_path t ht,hc.2 t⟩)
  let δ := C₀*(ε+h*(R/n))
  have hδ' : 0≤δ := by unfold δ; positivity
  have hbound (t : ℝ) (ht : t∈Icc 0 h) : f t ≤ g t+E/n+(L:ℝ)*δ := by
    have hl := hL.norm_sub_le (x:=(v t,c t)) (y:=(z t,c t))
      ⟨hf t ht,hc.2 t⟩ ⟨hz.feasible_path t ht,hc.2 t⟩
    simp only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] at hl
    have hb : running (v t) (c t)-g t≤(L:ℝ)*δ := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      exact hl.trans (mul_le_mul_of_nonneg_left (hnear t ht) L.coe_nonneg)
    have hc0 := poissonThreshold_cost_flux_ideal_error (by omega : 0<n) hK (fun j t => c t j)
      (M:=M) (t:=t) (fun j => (hc.2 t).1 j) (fun j => (hc.2 t).2 j)
      (strictMarkedHistory Prod.fst s.2 t)
    have hc1 := (le_abs_self _).trans hc0
    change f t-running (v t) (c t) ≤ N*(ℓ/(n:ℝ)*(M^2/2)) at hc1
    have heq : N*(ℓ/(n:ℝ)*(M^2/2))=E/n := by unfold E; ring
    rw [heq] at hc1
    linarith only [hb,hc1]
  have hI : (∫ t in 0..h,f t) ≤ ∫ t in 0..h,g t+(E/n+(L:ℝ)*δ) :=
    intervalIntegral.integral_mono_on hh.le hif (hig.add intervalIntegrable_const)
      (fun t ht => by simpa only [← add_assoc] using hbound t ht)
  rw [intervalIntegral.integral_add hig intervalIntegrable_const,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at hI
  have hT := terminal_cost_bound hA (v h) (z h)
    (show ‖v h-z h‖≤δ from hnear h ⟨hh.le,le_rfl⟩)
  have hTerm := (le_abs_self _).trans hT
  unfold actualCost poissonAuxFluxValue
  change (∫ t in 0..h,f t)+terminal A (v h)≤(∫ t in 0..h,g t)+terminal A (z h)+C*(ε+1/(n:ℝ))
  have hmain : (∫ t in 0..h,f t)+terminal A (v h) ≤
      (∫ t in 0..h,g t)+terminal A (z h)+(h*(E/n)+(h*(L:ℝ)+A*K)*δ) := by
    nlinarith only [hI,hTerm]
  apply hmain.trans
  have hU : δ≤C₀*(1+h*R)*(ε+1/(n:ℝ)) := by
    dsimp [δ]
    have h1 : 0≤C₀*(h*R)*ε := by positivity
    have h2 : 0≤C₀/(n:ℝ) := by positivity
    simp only [div_eq_mul_inv] at *
    nlinarith only [h1,h2]
  have hW := mul_le_mul_of_nonneg_left hU (show 0≤h*(L:ℝ)+A*K by positivity)
  have hQ : 0≤h*E*ε := by positivity
  unfold C
  simp only [div_eq_mul_inv] at hW hQ ⊢
  nlinarith only [hW,hQ]


#print axioms poissonAux_threshold_pathwise_upper
#print axioms poissonAux_pathwise_lower
end AABFluid
