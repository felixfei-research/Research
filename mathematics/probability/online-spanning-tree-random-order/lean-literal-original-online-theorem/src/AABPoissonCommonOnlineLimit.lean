import AABPoissonOriginalLimit
import AABRepairOnlineEnclosure
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl AABRepair
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1450000

theorem actual_control_penalty_monotone (K : ℕ) {h M A B : ℝ}
    (hh : 0≤h) (hM : 0≤M) (hA : 0≤A) (hab : A≤B) :
    continuousValue K h M A ≤ continuousValue K h M B := by
  unfold continuousValue
  apply le_csInf (continuousCosts_valid K hh hM (hA.trans hab)).1
  rintro x ⟨u,z,hu,hz,rfl⟩
  refine (csInf_le (continuousCosts_valid K hh hM hA).2 ⟨u,z,hu,hz,rfl⟩).trans ?_
  unfold actualCost terminal
  exact add_le_add_left (mul_le_mul_of_nonneg_right hab
    (Finset.sum_nonneg fun i _ => (hz.feasible_path h ⟨hh,le_rfl⟩).1 i)) _

theorem poisson_online_limit_lower_arbitrary_penalty {L : ℝ}
    (hL : Tendsto genuinePoissonOnlineCost atTop (𝓝 L))
    {h M A : ℝ} (hh : 0<h) (hh1 : h≤1) (hM : 0<M) (hA : 0≤A) (K : ℕ) (hK : 1≤K) :
    h*continuousValue K h M A ≤ (1+A/M)*L := by
  have H := genuine_poisson_auxiliary_value_limit K hK hh hM hA
  apply le_of_tendsto_of_tendsto (H.const_mul h) (hL.const_mul (1+A/M))
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hN := genuinePoissonUnrestrictedValue_unit_finite hn
  have hJ := genuinePoissonAuxValue_nonnegative hn hK hh hM hA
  have e := genuine_poisson_lower_value_comparison hn hK hh hh1 hM hA
  have H := (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN)).mpr e
  simpa [genuinePoissonOnlineCost,hn,ENNReal.toReal_mul,ENNReal.toReal_ofReal,hh.le,hJ,
    show 0≤1+A/M by positivity] using H

theorem actual_poisson_random_order_shared_online_limit :
    ∃ L : ℝ, 0≤L ∧ Tendsto trueSpanningExpectedValue atTop (𝓝 L) ∧
      Tendsto genuinePoissonOnlineCost atTop (𝓝 L) ∧
      ∀ (K : ℕ), 1≤K → ∀ {η M : ℝ}, 0<η → η<1 → 0<M →
        let J := continuousValue K (1-η) M (4/η)
        (1-η)*J/(1+(4/η)/M)≤L ∧ L≤J+(4/η)/K := by
  obtain ⟨P,hP0,hP,hPe⟩ := genuine_poisson_online_original_limit
  obtain ⟨D,hD0,hD⟩ := actualOnlineSpanningValue_converges
  let B := P + D + 1
  have hB : 0<B := by unfold B; linarith
  have hPB : P≤B := by unfold B; linarith
  have hDB : D≤B := by unfold B; linarith
  have E (ε : ℝ) (he : 0<ε) : |P-D|<ε := by
    let η : ℝ := min (1/4) (ε/(128*(B+1)))
    have hη : 0<η := lt_min (by norm_num) (by positivity)
    have hη4 : η≤(1:ℝ)/4 := min_le_left _ _
    have hη1 : η<1 := by linarith
    have hηB : 8*η*B≤ε/16 := by
      have H : η≤ε/(128*(B+1)) := min_le_right _ _
      have E := (le_div_iff₀ (by positivity : 0<128*(B+1))).mp H
      nlinarith only [E,hη]
    let A := (4+cStar)/η
    have hA : 0<A := div_pos (by linarith [cStar_nonneg_repair]) hη
    have hAP : 4/η≤A := div_le_div_of_nonneg_right (by linarith [cStar_nonneg_repair]) hη.le
    have hAD : cStar/η≤A := div_le_div_of_nonneg_right (by linarith) hη.le
    let M := A/η
    have hM : 0<M := div_pos hA hη
    have hAM : A/M=η := by unfold M; field_simp
    let δ : ℝ := min η (ε/(128*(A*M+1)))
    have hδ : 0<δ := lt_min hη (by positivity)
    have hδη : δ≤η := min_le_left _ _
    have hδ1 : δ<1 := hδη.trans_lt hη1
    let d := A*δ*M/2
    have hd0 : 0≤d := by unfold d; positivity
    have heD : 2*d≤ε/128 := by
      have H : δ≤ε/(128*(A*M+1)) := min_le_right _ _
      have E := (le_div_iff₀ (by positivity : 0<128*(A*M+1))).mp H
      unfold d
      nlinarith only [E,hδ]
    obtain ⟨k,hk⟩ := exists_nat_gt (16*A/ε)
    let K := k+1
    have hK : 1≤K := by dsimp [K]; omega
    have hK' : 0<(K:ℝ) := by exact_mod_cast (show 0<K by omega)
    have haK : A/(K:ℝ)<ε/16 := by
      apply (div_lt_iff₀ hK').mpr
      have H := (div_lt_iff₀ he).mp hk
      simp only [K,Nat.cast_add,Nat.cast_one]
      nlinarith only [H,he]
    let c := (1-δ)/(1-η)
    have hc0 : 0<c := div_pos (by linarith) (by linarith)
    have hc1 : 1≤c := (le_div_iff₀ (by linarith : 0<1-η)).mpr (by linarith)
    have hcη : c≤1+2*η := by
      apply (div_le_iff₀ (by linarith : 0<1-η)).mpr
      have hsq : η*η≤η/4 := by nlinarith only [mul_le_mul_of_nonneg_left hη4 hη.le]
      nlinarith only [hsq,hδ,hη]
    have hc2 : c≤2 := by linarith
    let J := continuousValue K (1-δ) M A
    let J₀ := continuousValue K (1-η) (c*M) A
    have hcompress : J₀≤c*J := actualControl_time_compression (by linarith) (by linarith)
      hM.le hA.le K
    have hPU : P≤c*J + A/K := by
      have H := (hPe K hK hη hη1 (mul_pos hc0 hM)).2
      have hJ₀ : continuousValue K (1-η) (c*M) (4/η) ≤ J₀ :=
        actual_control_penalty_monotone K (by linarith) (by positivity) (by positivity) hAP
      exact H.trans (add_le_add (hJ₀.trans hcompress) (div_le_div_of_nonneg_right hAP (Nat.cast_nonneg _)))
    have hDU : D≤c*J + A/K := by
      have H := online_limit_upper hD hη hη1.le (M:=c*M) (by positivity) K hK
      have hJ₀ : continuousValue K (1-η) (c*M) (cStar/η) ≤ J₀ :=
        actual_control_penalty_monotone K (by linarith) (by positivity)
          (div_nonneg cStar_nonneg_repair hη.le) hAD
      have HB : cStar/(η*(K+1))≤A/(K:ℝ) := by
        rw [← div_div]
        exact (div_le_div_of_nonneg_right hAD (by positivity)).trans
          (div_le_div_of_nonneg_left hA.le hK' (by linarith))
      exact H.trans (add_le_add (hJ₀.trans hcompress) HB)
    let a := 1+4*η
    have hPL : J≤a*P+d := by
      have H := poisson_online_limit_lower_arbitrary_penalty hP (h:=1-δ) (M:=M) (A:=A)
        (by linarith) (by linarith) hM hA.le K hK
      change (1-δ)*J≤(1+A/M)*P at H
      rw [hAM] at H
      have e : 1+η ≤ (1-δ)*a := by
        unfold a
        have h1 : δ*η≤η/4 := by
          have H1 := mul_le_mul_of_nonneg_right (hδη.trans hη4) hη.le
          linarith only [H1]
        nlinarith only [h1,hδη,hη]
      have ep := mul_le_mul_of_nonneg_right e hP0
      have hp : J≤a*P := (mul_le_mul_iff_of_pos_left (show 0<1-δ by linarith)).mp (by
        calc
          (1-δ)*J ≤ (1+η)*P := H
          _ ≤ ((1-δ)*a)*P := ep
          _ = (1-δ)*(a*P) := mul_assoc ..)
      linarith
    have hDL : J≤a*D+d := by
      have H := online_limit_lower hD (h:=1-δ) (M:=M) (A:=A) (b:=M)
        (by linarith) (by linarith) hM hM hA.le K hK
      have hd' : 1-(1-δ)=δ := by ring
      rw [hd',hAM] at H
      have H' := (div_le_iff₀ (by positivity : 0<1+η+η)).mp H
      have e := mul_nonneg (by positivity : 0≤2*η) hD0
      unfold a d
      nlinarith only [H',e]
    have ha1 : 1≤a := by unfold a; linarith
    have hca0 : 0≤c*a-1 := sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hc1 ha1)
    have hca : c*a-1≤8*η := by
      have E := mul_le_mul_of_nonneg_right hcη (by linarith : 0≤a)
      have h1 := mul_le_mul_of_nonneg_left hη4 hη.le
      unfold a at E
      nlinarith only [E,h1]
    have hw (x : ℝ) (hx0 : 0≤x) (hx : x≤B) :
        (c*a-1)*x+c*d+A/(K:ℝ)<ε := by
      have h1 := (mul_le_mul_of_nonneg_right hca hx0).trans
        (mul_le_mul_of_nonneg_left hx (by positivity : 0≤8*η))
      have h2 := mul_le_mul_of_nonneg_right hc2 hd0
      linarith only [h1,h2,hηB,heD,haK,he]
    have P_D := mul_le_mul_of_nonneg_left hDL hc0.le
    have D_P := mul_le_mul_of_nonneg_left hPL hc0.le
    rw [abs_lt]
    constructor
    · have H := hw P hP0 hPB
      nlinarith only [D_P,hDU,H]
    · have H := hw D hD0 hDB
      nlinarith only [P_D,hPU,H]
  have H : P=D := by
    by_contra h
    have hp : 0 < abs (P-D) := abs_pos.mpr (sub_ne_zero.mpr h)
    exact (lt_irrefl _) (E _ hp)
  exact ⟨P,hP0,H ▸ hD,hP,hPe⟩

#print axioms actual_poisson_random_order_shared_online_limit
end AABFluid
