import AABActualExpectedUpper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1700000
variable {n : ℕ}
attribute [local irreducible] actualVirtualReplay inclusiveVirtualReplay genuinePaidTotal virtualComponentCount terminal virtualState

local instance : MeasurableSpace (Option (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def originalGenuineAuxiliaryCost (K : ℕ) (M h A : ℝ) (D : Decision n)
    (u : OfferSample (CompleteEdge n)) : ℝ :=
  genuinePaidTotal K M D h u +
    A * ((virtualComponentCount (inclusiveVirtualReplay K M D h u):ℝ)-1)/n

def genuineAuxiliaryCosts (K n : ℕ) (M h A : ℝ) : Set ℝ :=
  {j | ∃ D : Decision n, (∀ e,Measurable (D e)) ∧
    j = ∫ u,originalGenuineAuxiliaryCost K M h A D u ∂genuineMarkedArrival (CompleteEdge n)}

def genuineAuxiliaryValue (K n : ℕ) (M h A : ℝ) : ℝ := sInf (genuineAuxiliaryCosts K n M h A)

theorem originalAuxiliaryCore_expected_gap (K : ℕ) (hK : 1 ≤ K) {M h A : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hn : 0 < n) (D : Decision n)
    (hD : ∀ e,Measurable (D e)) :
    |(∫ u,originalGenuineAuxiliaryCost K M h A D u ∂genuineMarkedArrival (CompleteEdge n)) -
     ∫ u,genuineCostCore K M h A D u ∂genuineMarkedArrival (CompleteEdge n)| ≤ A/n := by
  let μ := genuineMarkedArrival (CompleteEdge n)
  let g := genuineCostCore K M h A D
  let f := originalGenuineAuxiliaryCost K M h A D
  have hg : Integrable g μ := genuineCostCore_integrable K hM h hA D hD hn
  have hB (u : OfferSample (CompleteEdge n)) : ‖f u-g u‖ ≤ A/n := by
    have hterm := terminal_gap_at_most_one K (inclusiveVirtualReplay_valid K hK M D u h) hA hn
    rw [Real.norm_eq_abs,abs_sub_comm]
    change |genuinePaidTotal K M D h u + terminal A (virtualState (inclusiveVirtualReplay K M D h u) K) -
      (genuinePaidTotal K M D h u + A * ((virtualComponentCount (inclusiveVirtualReplay K M D h u):ℝ)-1)/n)| ≤ _
    rw [add_sub_add_left_eq_sub]
    exact hterm
  have hm : AEStronglyMeasurable f μ := by
    let f' (u : OfferSample (CompleteEdge n)) := genuinePaidTotal K M D h u +
      A * ((virtualComponentCount (actualVirtualReplay K M D h u):ℝ)-1)/n
    have hmP : Measurable (genuinePaidTotal K M D h) := by
      unfold genuinePaidTotal
      exact Finset.measurable_sum Finset.univ (fun e _ => replayJump_measurable h (genuinePaidScore K M D)
        (genuinePaidScore_measurable K M D hD) e)
    have hmGraph : Measurable (fun u : OfferSample (CompleteEdge n) => actualVirtualReplay K M D h u) :=
      (actualVirtualReplay_measurable K M D hD).comp
        ((measurable_const : Measurable fun _ : OfferSample (CompleteEdge n) => h).prodMk measurable_id)
    have hmT : Measurable (fun u : OfferSample (CompleteEdge n) =>
      A*((virtualComponentCount (actualVirtualReplay K M D h u):ℝ)-1)/n) :=
      (measurable_of_finite (fun b : VirtualPartition n => A*((virtualComponentCount b:ℝ)-1)/n)).comp
        hmGraph
    have hp : Measurable f' := hmP.add hmT
    exact hp.aestronglyMeasurable.congr ((strict_inclusive_ae_at_fixed_time K M D h).mono (fun u hx =>
      congrArg (fun b : VirtualPartition n => genuinePaidTotal K M D h u+
        A*((virtualComponentCount b:ℝ)-1)/n) hx))
  have hdiff : Integrable (fun u => f u-g u) μ :=
    Integrable.of_bound (hm.sub hg.aestronglyMeasurable) (A/n) (ae_of_all _ hB)
  have hf : Integrable f μ := by
    convert hdiff.add hg using 1
    funext u
    simp
  rw [← Real.norm_eq_abs,← integral_sub hf hg]
  change ‖∫ u,f u-g u ∂μ‖ ≤ A/n
  simpa using (norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ hB))

theorem genuineAuxiliaryCosts_valid (K : ℕ) (hK : 1 ≤ K) {M h A : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hn : 0 < n) :
    (genuineAuxiliaryCosts K n M h A).Nonempty ∧ BddBelow (genuineAuxiliaryCosts K n M h A) := by
  let D : Decision n := fun _ _ => false
  refine ⟨⟨_,D,fun _ => measurable_const,rfl⟩,⟨-(A/n),?_⟩⟩
  rintro x ⟨D,hD,rfl⟩
  have hI : 0 ≤ ∫ u,genuineCostCore K M h A D u ∂genuineMarkedArrival (CompleteEdge n) := integral_nonneg
    (fun u => genuineCostCore_nonnegative K M h hA D u hn)
  have h := (neg_le_abs _).trans (originalAuxiliaryCore_expected_gap K hK (h:=h) hM hA hn D hD)
  linarith only [hI,h]

theorem actualRateError_tendsto_zero (K : ℕ) {h : ℝ} (hh : h < 1) :
    Tendsto (fun n : ℕ => (cutTolerance n+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_atTop.1 hn) (b^2)] with n hbn
    by_cases hb : 0 ≤ b
    · exact (Real.le_sqrt hb (Nat.cast_nonneg n)).mpr hbn
    · exact (le_of_lt (lt_of_not_ge hb)).trans (Real.sqrt_nonneg _)
  have h1 : Tendsto (fun n : ℕ => 2/(Real.sqrt n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  have h2 : Tendsto (fun n : ℕ => (1:ℝ)/(n:ℝ)^2) atTop (𝓝 0) := by
    have hi := tendsto_one_div_atTop_nhds_zero_nat
    simpa [one_div,pow_succ] using hi.mul hi
  have h3 : Tendsto (fun n : ℕ => ((K:ℝ)+1/2)/n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have H : Tendsto (fun n : ℕ => (2/(Real.sqrt n)+1/(n:ℝ)^2+((K:ℝ)+1/2)/n)/(1-h)) atTop (𝓝 0) := by
    simpa using ((h1.add h2).add h3).div_const (1-h)
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn0
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hp := Real.sqrt_pos.mpr hn'
  have he := Real.sq_sqrt hn'.le
  unfold cutTolerance
  field_simp [(sub_pos.mpr hh).ne',hn'.ne',hp.ne']
  nlinarith only [congrArg (fun t : ℝ => 2*t) he]

theorem actualCutFailure_tendsto_zero :
    Tendsto (fun n : ℕ => 2*(4:ℝ)^n*((n:ℝ)^2+1)*Real.exp (-8*n)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (n:ℝ)^2 * Real.exp (-4*(n:ℝ))) atTop (𝓝 0) := by
    simpa [Real.rpow_natCast_mul,Real.rpow_two] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 4 (by norm_num)).comp hn
  have h0 : Tendsto (fun n : ℕ => Real.exp (-4*(n:ℝ))) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero,one_mul,Function.comp_apply,neg_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 4 (by norm_num)).comp hn
  have H : Tendsto (fun n : ℕ => 2*((n:ℝ)^2+1)*Real.exp (-4*n)) atTop (𝓝 0) := by
    have he (n : ℕ) : 2*((n:ℝ)^2+1)*Real.exp (-4*n) =
        (2:ℝ)*((n:ℝ)^2*Real.exp (-4*n)+Real.exp (-4*n)) := by ring
    simpa only [he,add_zero,mul_zero] using (h2.add h0).const_mul 2
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) H
  have hp : (4:ℝ)^n ≤ (Real.exp 4)^n := by
    apply pow_le_pow_left₀ (by norm_num) _ _
    exact (show (4:ℝ) ≤ 4+1 by norm_num).trans (by simpa [add_comm] using Real.add_one_le_exp 4)
  calc
    _ ≤ 2*(Real.exp 4)^n*((n:ℝ)^2+1)*Real.exp (-8*n) := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul,show (-8:ℝ)*n = -4*(n:ℝ)-(n:ℝ)*4 by ring,Real.exp_sub]
      field_simp [Real.exp_ne_zero] <;> ring

theorem genuineBadBound_tendsto_zero (K : ℕ) (M ε : ℝ) :
    Tendsto (fun n : ℕ => genuineBadBound K n M ε) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => (4*M)/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have h2 : Tendsto (fun n : ℕ => (M^2*M)/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  simpa [genuineBadBound] using actualCutFailure_tendsto_zero.add (((h1.const_mul (K:ℝ)).add h2).div_const (ε^2))

theorem genuine_uniform_clock_auxiliary_value_limit (K : ℕ) (hK : 1 ≤ K)
    {M h A : ℝ} (hM : 0 ≤ M) (hh0 : 0 ≤ h) (hh : h < 1) (hA : 0 ≤ A) :
    Tendsto (fun n : ℕ => genuineAuxiliaryValue K n M h A) atTop (𝓝 (continuousValue K h M A)) := by
  obtain ⟨CL,hCL,hL⟩ := genuine_expected_lower_quantitative K hK hM hh0 hh hA
  obtain ⟨CU,hCU,hU⟩ := threshold_expected_upper_quantitative K hK hM hh0 hh hA
  let J := continuousValue K h M A
  let G (n : ℕ) := genuineAuxiliaryValue K n M h A
  let B := h*(M^2/(1-h))+A
  rw [Metric.tendsto_nhds]
  intro η hη
  let ε := η/(4*(CL+CU+3))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have heL : CL*ε ≤ η/4 := by
    have hp : 0 < 4*(CL+CU+3) := by positivity
    unfold ε
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_nonneg hCU hη.le,hη]
  have heU : (CU+1)*ε ≤ η/4 := by
    have hp : 0 < 4*(CL+CU+3) := by positivity
    unfold ε
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_nonneg hCL hη.le,hη]
  let R (n : ℕ) := (cutTolerance n+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2)
  let b (n : ℕ) := genuineBadBound K n M ε
  let l (n : ℕ) := CL*R n+J*b n+A/n
  let r (n : ℕ) := CU*R n+B*b n+(M^2*M/n)/ε+A/n
  have hR : Tendsto R atTop (𝓝 0) := actualRateError_tendsto_zero K hh
  have hb : Tendsto b atTop (𝓝 0) := genuineBadBound_tendsto_zero K M ε
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hAdiv : Tendsto (fun n : ℕ => A/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have hMdiv : Tendsto (fun n : ℕ => (M^2*M)/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have hl' : Tendsto l atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (((hR.const_mul CL).add (hb.const_mul J)).add hAdiv)
  have hr' : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,zero_div] using
      ((((hR.const_mul CU).add (hb.const_mul B)).add (hMdiv.div_const ε)).add hAdiv)
  have hNE := (continuousCosts_valid K hh0 hM hA).1
  obtain ⟨j,⟨c,z,hc,hz,rfl⟩,hj⟩ :=
    exists_lt_of_csInf_lt hNE (show J < J+η/4 by linarith)
  filter_upwards [eventually_gt_atTop (0:ℕ), (tendsto_atTop.1 hn) M,
    hl'.eventually_lt_const (show (0:ℝ)<η/4 by positivity),
    hr'.eventually_lt_const (show (0:ℝ)<η/4 by positivity)] with n hn0 hMn hln hrn
  obtain ⟨hNe,hBb⟩ := genuineAuxiliaryCosts_valid K hK hM hA hn0
  have hlo : J-CL*ε-l n ≤ G n := by
    apply le_csInf hNe
    rintro v ⟨D,hD,rfl⟩
    have hl0 := hL hn0 hMn D hD ε hε
    have hgap := (neg_le_abs _).trans (originalAuxiliaryCore_expected_gap K hK (h:=h) hM hA hn0 D hD)
    change J ≤ (∫ u,genuineCostCore K M h A D u ∂genuineMarkedArrival (CompleteEdge n)) +
      CL*(ε+R n)+J*b n at hl0
    dsimp [l]
    nlinarith only [hl0,hgap]
  have hhi : G n ≤ actualCost h A c z+(CU+1)*ε+r n := by
    let D : Decision n := deterministicThresholdDecision K c
    have hD := deterministicThresholdDecision_measurable (n:=n) c hc.1
    let x := ∫ u,originalGenuineAuxiliaryCost K M h A D u ∂genuineMarkedArrival (CompleteEdge n)
    have hx : G n ≤ x := csInf_le hBb ⟨D,hD,rfl⟩
    have hu0 := hU hn0 hMn c hc z hz ε hε
    have hgap := (le_abs_self _).trans (originalAuxiliaryCore_expected_gap K hK (h:=h) hM hA hn0 D hD)
    change (∫ u,genuineCostCore K M h A D u ∂genuineMarkedArrival (CompleteEdge n)) ≤
      actualCost h A c z + CU*(ε+R n)+B*b n+ε+(M^2*M/n)/ε at hu0
    dsimp [r]
    nlinarith only [hx,hu0,hgap]
  change dist (G n) J < η
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hlo,hhi,hln,hrn,heL,heU,hj,hη]

#print axioms genuine_uniform_clock_auxiliary_value_limit

section Mixture
variable {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]

def randomizedGenuineAuxiliaryCosts (K n : ℕ) (M h A : ℝ) : Set ℝ :=
  {j | ∃ D : S → Decision n, (∀ s e,Measurable (D s e)) ∧
    Integrable (fun s => ∫ u,originalGenuineAuxiliaryCost K M h A (D s) u
      ∂genuineMarkedArrival (CompleteEdge n)) ν ∧
    j = ∫ s,∫ u,originalGenuineAuxiliaryCost K M h A (D s) u
      ∂genuineMarkedArrival (CompleteEdge n) ∂ν}

theorem genuine_auxiliary_mixture_inf_eq (K : ℕ) (hK : 1 ≤ K) {M h A : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hn : 0 < n) :
    sInf (randomizedGenuineAuxiliaryCosts ν K n M h A) = genuineAuxiliaryValue K n M h A := by
  obtain ⟨hne,hbdd⟩ := genuineAuxiliaryCosts_valid K hK hM hA hn
  let v := genuineAuxiliaryValue K n M h A
  have hsub : genuineAuxiliaryCosts K n M h A ⊆ randomizedGenuineAuxiliaryCosts ν K n M h A := by
    rintro j ⟨D,hD,rfl⟩
    refine ⟨fun _ => D,fun _ => hD,integrable_const _,?_⟩
    simp
  have hl : ∀ j ∈ randomizedGenuineAuxiliaryCosts ν K n M h A, v ≤ j := by
    rintro j ⟨D,hD,hI,rfl⟩
    have hpol (s : S) : v ≤ ∫ u,originalGenuineAuxiliaryCost K M h A (D s) u
        ∂genuineMarkedArrival (CompleteEdge n) := csInf_le hbdd ⟨D s,hD s,rfl⟩
    have hi := integral_mono (integrable_const v) hI hpol
    simpa using hi
  have hb : BddBelow (randomizedGenuineAuxiliaryCosts ν K n M h A) := ⟨v,hl⟩
  have hn' := hne.mono hsub
  refine le_antisymm (le_csInf hne (fun y hy => csInf_le hb (hsub hy))) (le_csInf hn' hl)

#print axioms genuine_auxiliary_mixture_inf_eq
end Mixture
