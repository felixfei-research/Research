import AABRepairOnlineUpper
import AABRepairTimeCompression
import Mathlib.Topology.MetricSpace.Cauchy
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 2400000

theorem cStar_nonneg_repair : 0 ≤ cStar := by
  have H := choosePrice_pos (q:=(1/16:ℝ)) (by norm_num) (by norm_num)
  unfold cStar
  positivity

theorem costError_plus_early_vanishes (η : ℝ) :
    Tendsto (fun n : ℕ => costError η n + (n:ℝ)*(2*(n:ℝ)⁻¹^4)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi := tendsto_inv_atTop_zero.comp hn
  have h := (costError_vanishes (η:=η)).add ((hi.pow 3).const_mul 2)
  rw [show (0:ℝ) + 2 * 0^3 = 0 by norm_num] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  congr 1
  simp only [Function.comp_apply]
  field_simp [hn']
  <;> ring

theorem trueSpanning_nonnegative_bounded_eventually :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, 0 ≤ trueSpanningExpectedValue n ∧ trueSpanningExpectedValue n ≤ B := by
  let J := continuousValue 1 (1/2) 1 (cStar/(1/2))
  let C := cStar/1
  let B := |J|+|C|+3
  refine ⟨B, by dsimp [B]; positivity,?_⟩
  have hJ := genuine_uniform_clock_auxiliary_value_limit 1 le_rfl (M:=1) (h:=1/2) (A:=cStar/(1/2))
    (by norm_num) (by norm_num) (by norm_num) (div_nonneg cStar_nonneg_repair (by norm_num))
  filter_upwards [trueSpanning_repair_upper (η:=1/2) (by norm_num) (by norm_num),
    hJ.eventually_lt_const (show J < J+1 by linarith),
    (costError_plus_early_vanishes (1/2)).eventually_lt_const (show (0:ℝ)<1 by norm_num)]
    with n H hJ hE
  have hn := H.2 1 le_rfl 1 (by norm_num)
  have h0 : 0 ≤ trueSpanningExpectedValue n := le_csInf H.1
    (fun _ hc => (trueSpanningExpectedCosts_bddBelow n).choose_spec hc |> fun _ => by
      rcases hc with ⟨D,_,rfl⟩
      apply integral_nonneg_of_ae
      filter_upwards [actual_offer_coordinates_support n] with u hw
      unfold shadowTotal
      exact Finset.sum_nonneg (fun e _ => by unfold shadowPaidAmount; split; exact (hw e).1; exact le_rfl))
  have hna : trueSpanningExpectedValue n ≤ genuineAuxiliaryValue 1 n 1 (1/2) (cStar/(1/2)) +
      C + (costError (1/2) n + (n:ℝ)*(2*(n:ℝ)⁻¹^4)) := by
    have hh : (1:ℝ)-1/2=1/2 := by norm_num
    rw [hh] at hn
    norm_num only [Nat.cast_one] at hn
    change trueSpanningExpectedValue n ≤ genuineAuxiliaryValue 1 n 1 (1/2) (cStar/(1/2)) +
      C + costError (1/2) n + (n:ℝ)*(2*(n:ℝ)⁻¹^4) at hn
    linarith only [hn]
  exact ⟨h0,by dsimp [B]; linarith only [hna,hJ,hE,le_abs_self J,le_abs_self C]⟩

theorem online_asymptotic_pair_bound {η δ A M b : ℝ}
    (hη : 0<η) (hη1 : η<1) (hδ : 0<δ) (hδη : δ≤η)
    (hA : A=cStar/η) (hM : 0<M) (hb : 0<b) (K : ℕ) (hK : 1≤K)
    (ε : ℝ) (hε : 0<ε) :
    let c := (1-δ)/(1-η)
    ∃ N : ℕ, ∀ n m : ℕ, N≤n → N≤m →
      trueSpanningExpectedValue n ≤
        c*((1+A/M+A/b)*trueSpanningExpectedValue m + A*δ*b/2+ε)
          + A/(K+1)+ε+ε := by
  let h₀ := 1-η
  let h := 1-δ
  let c := h/h₀
  have h₀p : 0<h₀ := sub_pos.mpr hη1
  have hh₀ : h₀ ≤ h := sub_le_sub_left hδη _
  have hh : h < 1 := sub_lt_self _ hδ
  have hA0 : 0 ≤ A := by rw [hA]; exact div_nonneg cStar_nonneg_repair hη.le
  have hc : 0 < c := div_pos (h₀p.trans_le hh₀) h₀p
  let J₀ := continuousValue K h₀ (c*M) A
  let J := continuousValue K h M A
  have hcomp : J₀ ≤ c*J := actualControl_time_compression h₀p hh₀ hM.le hA0 K
  have L₀ : Tendsto (fun n => genuineAuxiliaryValue K n (c*M) h₀ A) atTop (𝓝 J₀) :=
    genuine_uniform_clock_auxiliary_value_limit K hK (mul_nonneg hc.le hM.le) h₀p.le
      (sub_lt_self _ hη) hA0
  have L : Tendsto (fun n => genuineAuxiliaryValue K n M h A) atTop (𝓝 J) :=
    genuine_uniform_clock_auxiliary_value_limit K hK hM.le (h₀p.le.trans hh₀) hh hA0
  have Ev : ∀ᶠ n : ℕ in atTop,
      trueSpanningExpectedValue n ≤ J₀ + A/(K+1)+ε+ε ∧
      J ≤ (1+A/M+A/b)*trueSpanningExpectedValue n + A*δ*b/2+ε := by
    filter_upwards [trueSpanning_repair_upper hη hη1.le,
      L₀.eventually_lt_const (show J₀<J₀+ε by linarith),
      L.eventually_const_lt (show J-ε<J by linarith),
      (costError_plus_early_vanishes η).eventually_lt_const hε,
      eventually_gt_atTop (0:ℕ),tendsto_natCast_atTop_atTop.eventually_ge_atTop M,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop b] with n hU hJ₀ hJ hErr hn hnm hnb
    have hu := hU.2 K hK (c*M) (mul_nonneg hc.le hM.le)
    have he : cStar/(η*(K+1)) = A/(K+1) := by rw [hA,div_div]
    rw [he,← hA] at hu
    have hl := actual_spanning_inf_lower_comparison K hK hM hb hn hnm hnb
      (h₀p.le.trans hh₀) hh.le hA0 hU.1
    have hz : 1-h=δ := by unfold h; ring
    rw [hz] at hl
    exact ⟨by linarith only [hu,hJ₀,hErr],by linarith only [hl,hJ]⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 Ev
  refine ⟨N,fun n m hn hm => ?_⟩
  have h1 := (hN n hn).1
  have h2 := (hN m hm).2
  have h3 := mul_le_mul_of_nonneg_left h2 hc.le
  linarith only [h1,hcomp,h3]

#print axioms online_asymptotic_pair_bound

theorem actualOnlineSpanningValue_converges :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto trueSpanningExpectedValue atTop (𝓝 L) := by
  obtain ⟨B,hB,hev⟩ := trueSpanning_nonnegative_bounded_eventually
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 hev
  have H : CauchySeq trueSpanningExpectedValue := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let η := min (1/4:ℝ) (ε/(32*(B+1)))
    have hη : 0<η := lt_min (by norm_num) (by positivity)
    have hηq : η ≤ 1/4 := min_le_left _ _
    have hη1 : η<1 := hηq.trans_lt (by norm_num)
    have hηε : η ≤ ε/(32*(B+1)) := min_le_right _ _
    let A := cStar/η
    have hA0 : 0 ≤ A := div_nonneg cStar_nonneg_repair hη.le
    let M := 1+64*A*(B+1)/ε
    have hM : 0<M := by unfold M; positivity
    have ha : A/M ≤ ε/(64*(B+1)) := by
      apply (div_le_div_iff₀ hM (by positivity : 0<64*(B+1))).mpr
      have hp : 0 ≤ ε := hε.le
      unfold M
      field_simp [hε.ne']
      nlinarith
    let δ := min (η/2) (ε/(32*(A+1)*(M+1)))
    have hδ : 0<δ := lt_min (by positivity) (by positivity)
    have hδη : δ≤η := (min_le_left _ _).trans (by linarith)
    have hδε : δ≤ε/(32*(A+1)*(M+1)) := min_le_right _ _
    obtain ⟨k,hk⟩ := exists_nat_gt (8*A/ε)
    let K := k+1
    have hK : 1≤K := by unfold K; omega
    have hAK : A/(K+1) ≤ ε/8 := by
      apply (div_le_div_iff₀ (by positivity : 0<(K:ℝ)+1) (by norm_num : (0:ℝ)<8)).mpr
      have hk' := (div_lt_iff₀ hε).mp hk
      have hkk : (k:ℝ) ≤ (K:ℝ)+1 := by dsimp [K]; push_cast; linarith
      nlinarith only [hk',mul_le_mul_of_nonneg_right hkk hε.le]
    let c := (1-δ)/(1-η)
    have hden : 0<1-η := sub_pos.mpr hη1
    have hc1 : 1≤c := (le_div_iff₀ hden).mpr (by linarith)
    have hc2 : c≤2 := (div_le_iff₀ hden).mpr (by linarith)
    have hcd := (div_mul_cancel₀ (1-δ) hden.ne' : c*(1-η)=1-δ)
    have hcη : c-1≤2*η := by nlinarith only [hcd,hδ,mul_le_mul_of_nonneg_right hc2 hη.le]
    obtain ⟨N,hN⟩ := online_asymptotic_pair_bound hη hη1 hδ hδη (A:=A) rfl hM hM K hK
      (ε/32) (by positivity)
    refine ⟨max N N₀,?_⟩
    intro n hn m hm
    have near (i j : ℕ) (hi : max N N₀ ≤ i) (hj : max N N₀ ≤ j) :
        trueSpanningExpectedValue i - trueSpanningExpectedValue j < ε := by
      let x := trueSpanningExpectedValue j
      have hx := hN₀ j ((le_max_right N N₀).trans hj)
      change 0≤x ∧ x≤B at hx
      have hpair := hN i j ((le_max_left N N₀).trans hi) ((le_max_left N N₀).trans hj)
      change trueSpanningExpectedValue i ≤
        c*((1+A/M+A/M)*x + A*δ*M/2+ε/32) + A/(K+1)+ε/32+ε/32 at hpair
      have h₁ : (c-1)*x ≤ ε/16 := by
        calc
          _ ≤ (2*η)*x := mul_le_mul_of_nonneg_right hcη hx.1
          _ ≤ (2*η)*B := mul_le_mul_of_nonneg_left hx.2 (by positivity)
          _ ≤ (2*(ε/(32*(B+1))))*B :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hηε (by norm_num)) hB.le
          _ ≤ _ := by
            have hd : 0 < 32*(B+1) := by positivity
            field_simp [hd.ne']
            nlinarith
      have h₂ : c*(2*(A/M)*x) ≤ ε/16 := by
        calc
          _ ≤ 2*(2*(A/M)*x) := mul_le_mul_of_nonneg_right hc2
            (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hA0 hM.le)) hx.1)
          _ ≤ 2*(2*(ε/(64*(B+1)))*x) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ha (by norm_num)) hx.1) (by norm_num)
          _ ≤ 2*(2*(ε/(64*(B+1)))*B) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx.2 (by positivity)) (by norm_num)
          _ ≤ _ := by
            have hd : 0 < 64*(B+1) := by positivity
            field_simp [hd.ne']
            nlinarith
      have h₃ : c*(A*δ*M/2) ≤ ε/32 := by
        calc
          _ ≤ 2*(A*δ*M/2) := mul_le_mul_of_nonneg_right hc2 (by positivity)
          _ = A*δ*M := by ring
          _ ≤ A*(ε/(32*(A+1)*(M+1)))*M := by gcongr
          _ ≤ _ := by
            have hd : 0 < 32*(A+1)*(M+1) := by positivity
            field_simp [hd.ne']
            nlinarith only [mul_nonneg hε.le hA0,mul_nonneg hε.le hM.le,hε]
      have h₄ : c*(ε/32) ≤ ε/16 := by nlinarith only [mul_le_mul_of_nonneg_right hc2 (by positivity : 0≤ε/32)]
      nlinarith only [hpair,h₁,h₂,h₃,h₄,hAK,hε]
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith only [near m n hm hn],near n m hn hm⟩
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete H
  exact ⟨L,ge_of_tendsto hL (hev.mono fun _ h => h.1),hL⟩

#print axioms actualOnlineSpanningValue_converges
