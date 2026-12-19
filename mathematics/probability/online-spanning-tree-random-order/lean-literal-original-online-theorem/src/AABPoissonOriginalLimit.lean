import AABPoissonHorizonValue
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1000000

def genuinePoissonOnlineCost (n : ℕ) : ℝ :=
  if h : 2≤n then (genuinePoissonUnrestrictedValue h 1).toReal else 0

theorem genuinePoissonOnlineCost_nonnegative (n : ℕ) : 0≤genuinePoissonOnlineCost n := by
  unfold genuinePoissonOnlineCost
  split
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

theorem genuinePoissonAuxValue_nonnegative {n K : ℕ} (hn : 2≤n) (hK : 1≤K)
    {h M B : ℝ} (hh : 0<h) (hM : 0<M) (hB : 0≤B) :
    0≤genuinePoissonAuxValue K n h M B := by
  apply le_csInf (genuinePoissonAuxCosts_valid hn K hK hh hM hB).1
  rintro x ⟨D,hD,rfl⟩
  exact integral_nonneg fun s => genuinePoissonAuxCost_nonnegative (by omega) hB hM.le K h D s

theorem genuinePoissonUnrestrictedValue_unit_finite {n : ℕ} (hn : 2≤n) :
    genuinePoissonUnrestrictedValue hn 1 ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩)
    (genuine_poisson_upper_value_comparison (K:=1) hn le_rfl
      (η:=(1:ℝ)/2) (M:=1) (by norm_num) (by norm_num) (by norm_num))

theorem genuine_poisson_online_real_comparisons {n K : ℕ} (hn : 2≤n) (hK : 1≤K)
    {η M : ℝ} (hη : 0<η) (hη1 : η<1) (hM : 0<M) :
    let J := genuinePoissonAuxValue K n (1-η) M (4/η)
    (1-η)*J ≤ (1+(4/η)/M)*genuinePoissonOnlineCost n ∧
    genuinePoissonOnlineCost n ≤ J+(4/η)/K := by
  dsimp only
  have hfinite := genuinePoissonUnrestrictedValue_unit_finite hn
  have hJ := genuinePoissonAuxValue_nonnegative hn hK (h:=1-η) (M:=M) (B:=4/η)
    (by linarith) hM (by positivity)
  have H := genuine_poisson_lower_value_comparison hn hK (h:=1-η) (M:=M) (B:=4/η)
    (by linarith) (by linarith) hM (by positivity)
  have H' := genuine_poisson_upper_value_comparison hn hK hη hη1 hM
  have hm0 : 0≤1+(4/η)/M := by positivity
  have hm1 : 0≤(4/η)/(K:ℝ) := by positivity
  have hA0 : 0≤1-η := by linarith
  constructor
  · have E := (ENNReal.toReal_le_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite)).mpr H
    simpa [genuinePoissonOnlineCost,hn,ENNReal.toReal_mul,ENNReal.toReal_ofReal,hJ,hm0,hA0] using E
  · have E := (ENNReal.toReal_le_toReal hfinite
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩)).mpr H'
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top] at E
    simpa [genuinePoissonOnlineCost,hn,ENNReal.toReal_ofReal,hJ,hm1] using E

theorem genuine_poisson_online_eventually_bounded :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, genuinePoissonOnlineCost n≤C := by
  let J := continuousValue 1 ((1:ℝ)/2) 1 8
  have H := genuine_poisson_auxiliary_value_limit 1 le_rfl (h:=(1:ℝ)/2) (M:=1) (A:=8)
    (by norm_num) (by norm_num) (by norm_num)
  have HJ : ∀ᶠ n : ℕ in atTop, genuinePoissonAuxValue 1 n ((1:ℝ)/2) 1 8 < J+1 :=
    H.eventually (gt_mem_nhds (show J<J+1 by linarith))
  refine ⟨|J|+10,by positivity,?_⟩
  filter_upwards [HJ,eventually_ge_atTop (2:ℕ)] with n hj hn
  have E := (genuine_poisson_online_real_comparisons (K:=1) hn le_rfl (η:=(1:ℝ)/2) (M:=1)
    (by norm_num) (by norm_num) (by norm_num)).2
  norm_num at E
  linarith only [E,hj,le_abs_self J]

theorem genuine_poisson_online_cost_cauchy : CauchySeq genuinePoissonOnlineCost := by
  obtain ⟨C,hC,hCe⟩ := genuine_poisson_online_eventually_bounded
  apply Metric.cauchySeq_iff.mpr
  intro δ hδ
  let η : ℝ := min (1/4) (δ/(64*(C+1)))
  let A : ℝ := 4/η
  let M : ℝ := A/η
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  have hη4 : η≤(1:ℝ)/4 := min_le_left _ _
  have hη1 : η<1 := by linarith
  have hA : 0<A := by unfold A; positivity
  have hM : 0<M := by unfold M; positivity
  have hratio : A/M=η := by unfold M; field_simp
  have hηC : 4*η*C≤δ/16 := by
    have e : η≤δ/(64*(C+1)) := min_le_right _ _
    have E := (le_div_iff₀ (by positivity : 0<64*(C+1))).mp e
    nlinarith only [E,hη]
  obtain ⟨k,hk⟩ := exists_nat_gt (16*A/δ)
  let K := k+1
  have hK : 1≤K := by dsimp [K]; omega
  have hK' : 0<(K:ℝ) := by exact_mod_cast (show 0<K by omega)
  have haK : A/(K:ℝ)<δ/16 := by
    apply (div_lt_iff₀ hK').mpr
    have H := (div_lt_iff₀ hδ).mp hk
    simp only [K,Nat.cast_add,Nat.cast_one]
    nlinarith only [H,hδ]
  let J := continuousValue K (1-η) M A
  let Jn (n : ℕ) := genuinePoissonAuxValue K n (1-η) M A
  have H := genuine_poisson_auxiliary_value_limit K hK (h:=1-η) (M:=M) (A:=A)
    (by linarith) hM hA.le
  have Hδ : ∀ᶠ n : ℕ in atTop, dist (Jn n) J < δ/8 :=
    (Metric.tendsto_nhds.mp H) _ (by positivity)
  have HF : ∀ᶠ n : ℕ in atTop,
      dist (Jn n) J < δ/8 ∧ genuinePoissonOnlineCost n≤C ∧ 2≤n :=
    Hδ.and (hCe.and (eventually_ge_atTop 2))
  obtain ⟨N,hN⟩ := eventually_atTop.mp HF
  have hclose (n : ℕ) (hn : N≤n) : |genuinePoissonOnlineCost n-J| < δ/2 := by
    obtain ⟨hD,hCₙ,hn'⟩ := hN n hn
    have E := genuine_poisson_online_real_comparisons hn' hK hη hη1 hM
    change (1-η)*Jn n≤(1+A/M)*genuinePoissonOnlineCost n ∧
      genuinePoissonOnlineCost n≤Jn n+A/(K:ℝ) at E
    rw [hratio] at E
    rw [Real.dist_eq,abs_lt] at hD
    have hb : Jn n - genuinePoissonOnlineCost n ≤ 4*η*C := by
      by_cases hnon : 0 ≤ Jn n-genuinePoissonOnlineCost n
      · have h1 : (1/2:ℝ)*(Jn n-genuinePoissonOnlineCost n) ≤
            (1-η)*(Jn n-genuinePoissonOnlineCost n) :=
          mul_le_mul_of_nonneg_right (by linarith) hnon
        have h2 := mul_le_mul_of_nonneg_left hCₙ (by positivity : 0≤2*η)
        nlinarith only [h1,h2,E.1]
      · linarith only [hnon,mul_nonneg (by positivity : 0≤4*η) hC.le]
    rw [abs_lt]
    exact ⟨by linarith only [hb,hηC,hD.1,hδ],by linarith only [E.2,haK,hD.2,hδ]⟩
  refine ⟨N,fun m hm n hn => ?_⟩
  have hm' : dist (genuinePoissonOnlineCost m) J < δ/2 := by simpa [Real.dist_eq] using hclose m hm
  have hn' : dist J (genuinePoissonOnlineCost n) < δ/2 := by
    rw [dist_comm]
    simpa [Real.dist_eq] using hclose n hn
  exact (dist_triangle _ J _).trans_lt (by linarith only [hm',hn'])

theorem genuine_poisson_online_original_limit :
    ∃ L : ℝ, 0≤L ∧ Tendsto genuinePoissonOnlineCost atTop (𝓝 L) ∧
      ∀ (K : ℕ), 1≤K → ∀ {η M : ℝ}, 0<η → η<1 → 0<M →
        let J := continuousValue K (1-η) M (4/η)
        (1-η)*J/(1+(4/η)/M)≤L ∧ L≤J+(4/η)/K := by
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete genuine_poisson_online_cost_cauchy
  refine ⟨L,ge_of_tendsto (x:=(atTop : Filter ℕ)) hL (Eventually.of_forall genuinePoissonOnlineCost_nonnegative),hL,?_⟩
  intro K hK η M hη hη1 hM
  let J := continuousValue K (1-η) M (4/η)
  let Jn (n : ℕ) := genuinePoissonAuxValue K n (1-η) M (4/η)
  have H : Tendsto Jn atTop (𝓝 J) := genuine_poisson_auxiliary_value_limit K hK
    (by linarith) hM (by positivity)
  have E : ∀ᶠ n : ℕ in atTop,
      (1-η)*Jn n≤(1+(4/η)/M)*genuinePoissonOnlineCost n ∧
      genuinePoissonOnlineCost n≤Jn n+(4/η)/(K:ℝ) :=
    (eventually_ge_atTop 2).mono fun n hn => genuine_poisson_online_real_comparisons hn hK hη hη1 hM
  have H1 := le_of_tendsto_of_tendsto (H.const_mul (1-η)) (hL.const_mul (1+(4/η)/M))
    (E.mono fun _ h => h.1)
  have H2 := le_of_tendsto_of_tendsto hL (H.add_const ((4/η)/(K:ℝ))) (E.mono fun _ h => h.2)
  exact ⟨(div_le_iff₀ (by positivity : 0<1+(4/η)/M)).mpr (by simpa [mul_comm] using H1),H2⟩

#print axioms genuine_poisson_online_original_limit
#print axioms genuine_poisson_online_real_comparisons
end AABFluid
