import AABPoissonCommonOnlineLimit
import AABPoissonRandomizedUnrestricted
import AABEffective
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1100000

def genuineSeededPoissonOnlineCost {R : Type*} [MeasurableSpace R] (ρ : Measure R) (n : ℕ) : ℝ :=
  if h : 2≤n then (genuinePoissonSeededValue ρ h 1).toReal else 0

theorem genuineSeededPoissonOnlineCost_exact {R : Type*} [MeasurableSpace R] (ρ : Measure R)
    [IsProbabilityMeasure ρ] :
    genuineSeededPoissonOnlineCost ρ = genuinePoissonOnlineCost := by
  funext n
  unfold genuineSeededPoissonOnlineCost genuinePoissonOnlineCost
  split
  · rename_i hn
    rw [independent_seed_preserves_poisson_unrestricted_value]
  · rename_i hn
    rfl

theorem raw_clock_and_seeded_poisson_shared_limit {R : Type*} [MeasurableSpace R]
    (ρ : Measure R) [IsProbabilityMeasure ρ] :
    ∃ L : ℝ, 0≤L ∧ Tendsto trueSpanningExpectedValue atTop (𝓝 L) ∧
      Tendsto (genuineSeededPoissonOnlineCost ρ) atTop (𝓝 L) ∧
      ∀ (K : ℕ), 1≤K → ∀ {η M : ℝ}, 0<η → η<1 → 0<M →
        let J := continuousValue K (1-η) M (4/η)
        (1-η)*J/(1+(4/η)/M)≤L ∧ L≤J+(4/η)/K := by
  rw [genuineSeededPoissonOnlineCost_exact]
  exact actual_poisson_random_order_shared_online_limit

def poissonOriginalBracketWidth (K : ℕ) (η M : ℝ) : ℝ :=
  let J := continuousValue K (1-η) M (4/η)
  (J+(4/η)/K) - (1-η)*J/(1+(4/η)/M)

theorem poissonOriginalBracketWidth_bound {L η M : ℝ} {K : ℕ}
    (hη : 0<η) (hη1 : η<1) (hM : 0<M)
    (E : let J := continuousValue K (1-η) M (4/η)
      (1-η)*J/(1+(4/η)/M)≤L ∧ L≤J+(4/η)/K) :
    0≤poissonOriginalBracketWidth K η M ∧
    poissonOriginalBracketWidth K η M ≤ ((1+(4/η)/M)/(1-η)-1)*L+(4/η)/K := by
  let J := continuousValue K (1-η) M (4/η)
  let a := 1+(4/η)/M
  let b := 1-η
  let c := (4/η)/(K:ℝ)
  change b*J/a≤L ∧ L≤J+c at E
  change 0≤(J+c)-b*J/a ∧ (J+c)-b*J/a≤(a/b-1)*L+c
  have hb : 0<b := by unfold b; linarith
  have ha : 0<a := by unfold a; positivity
  have hba : b≤a := by unfold a b; linarith only [div_nonneg (div_nonneg (by norm_num : (0:ℝ)≤4) hη.le) hM.le,hη]
  have hmult : 0≤a/b-1 := sub_nonneg.mpr ((le_div_iff₀ hb).mpr (by simpa using hba))
  have hmul : (a/b-1)*(b*J/a) ≤ (a/b-1)*L := mul_le_mul_of_nonneg_left E.1 hmult
  have E' : (a/b-1)*(b*J/a) = J-b*J/a := by field_simp
  rw [E'] at hmul
  exact ⟨by linarith only [E.1,E.2],by linarith only [hmul]⟩

theorem poissonOriginalBracketWidth_tendsto_zero {L : ℝ}
    (E : ∀ (K : ℕ), 1≤K → ∀ {η M : ℝ}, 0<η → η<1 → 0<M →
        let J := continuousValue K (1-η) M (4/η)
        (1-η)*J/(1+(4/η)/M)≤L ∧ L≤J+(4/η)/K)
    (K : ℕ→ℕ) (η M : ℕ→ℝ)
    (hp : ∀ᶠ n in atTop, 1≤K n ∧ 0<η n ∧ η n<1 ∧ 0<M n)
    (hη : Tendsto η atTop (𝓝 0))
    (hK : Tendsto (fun n => (K n:ℝ)*η n) atTop atTop)
    (hM : Tendsto (fun n => M n*η n) atTop atTop) :
    Tendsto (fun n => poissonOriginalBracketWidth (K n) (η n) (M n)) atTop (𝓝 0) := by
  have hk : Tendsto (fun n => (4/η n)/(K n:ℝ)) atTop (𝓝 0) := by
    simpa only [div_div,mul_comm] using (tendsto_const_nhds (x:=(4:ℝ))).div_atTop hK
  have hm : Tendsto (fun n => (4/η n)/M n) atTop (𝓝 0) := by
    simpa only [div_div,mul_comm] using (tendsto_const_nhds (x:=(4:ℝ))).div_atTop hM
  have hA : Tendsto (fun n => 1+(4/η n)/M n) atTop (𝓝 ((1:ℝ)+0)) :=
    tendsto_const_nhds.add hm
  have hB : Tendsto (fun n => 1-η n) atTop (𝓝 ((1:ℝ)-0)) :=
    tendsto_const_nhds.sub hη
  have hC : Tendsto (fun n => ((1+(4/η n)/M n)/(1-η n)-1)*L+(4/η n)/(K n:ℝ)) atTop (𝓝 0) := by
    have H : Tendsto (fun n => (1+(4/η n)/M n)/(1-η n)) atTop (𝓝 ((1+0)/(1-0))) :=
      hA.div hB (by norm_num)
    have H' := ((H.sub_const 1).mul_const L).add hk
    simpa using H'
  have H0 : ∀ᶠ n in atTop, 0≤poissonOriginalBracketWidth (K n) (η n) (M n) :=
    hp.mono fun n h => (poissonOriginalBracketWidth_bound h.2.1 h.2.2.1 h.2.2.2
      (E (K n) h.1 h.2.1 h.2.2.1 h.2.2.2)).1
  have HH : ∀ᶠ n in atTop, poissonOriginalBracketWidth (K n) (η n) (M n) ≤
      ((1+(4/η n)/M n)/(1-η n)-1)*L+(4/η n)/(K n:ℝ) :=
    hp.mono fun n h => (poissonOriginalBracketWidth_bound h.2.1 h.2.2.1 h.2.2.2
      (E (K n) h.1 h.2.1 h.2.2.1 h.2.2.2)).2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC H0 HH

theorem poissonOnlineControl_rational_enclosure (K : ℕ) (η M ε : ℚ)
    (hη : 0<η) (hη1 : η<1) (hM : 0<M) (hε : 0<ε) :
    let A : ℚ := 4/η
    let q := certifiedGridValue K (1-η) M A ε
    let r := certifiedRadius K (1-η) M A ε
    0 ≤ r ∧ 2*r < ε ∧
      ((q-r:ℚ):ℝ) ≤ continuousValue K (1-(η:ℝ)) (M:ℝ) (4/(η:ℝ)) ∧
        continuousValue K (1-(η:ℝ)) (M:ℝ) (4/(η:ℝ)) ≤ ((q+r:ℚ):ℝ) := by
  have E := effective_rational_control_enclosure K (1-η) M (4/η) ε
    (sub_pos.mpr hη1) hM (by positivity) hε
  simpa using E

#print axioms raw_clock_and_seeded_poisson_shared_limit
#print axioms poissonOriginalBracketWidth_tendsto_zero
#print axioms poissonOnlineControl_rational_enclosure
end AABFluid
