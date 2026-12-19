import AABRepairOnlineCauchy
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
set_option maxHeartbeats 1400000

theorem online_limit_upper {L η M : ℝ} (hL : Tendsto trueSpanningExpectedValue atTop (𝓝 L))
    (hη : 0<η) (hη1 : η≤1) (hM : 0≤M) (K : ℕ) (hK : 1≤K) :
    L ≤ continuousValue K (1-η) M (cStar/η) + cStar/(η*(K+1)) := by
  let A := cStar/η
  let B := cStar/(η*(K+1))
  have hA : 0 ≤ A := div_nonneg cStar_nonneg_repair hη.le
  have hJ := genuine_uniform_clock_auxiliary_value_limit K hK (M:=M) (h:=1-η) (A:=A)
    hM (sub_nonneg.mpr hη1) (sub_lt_self _ hη) hA
  have hJ' := (hJ.add_const B).add (costError_plus_early_vanishes η)
  rw [add_zero] at hJ'
  apply le_of_tendsto_of_tendsto hL hJ'
  filter_upwards [trueSpanning_repair_upper hη hη1] with n H
  have Hn := H.2 K hK M hM
  change trueSpanningExpectedValue n ≤ (genuineAuxiliaryValue K n M (1-η) A + B) +
    (costError η n + (n:ℝ)*(2*(n:ℝ)⁻¹^4))
  linarith only [Hn]

theorem online_limit_lower {L h M A b : ℝ} (hL : Tendsto trueSpanningExpectedValue atTop (𝓝 L))
    (hh0 : 0≤h) (hh : h<1) (hM : 0<M) (hb : 0<b) (hA : 0≤A) (K : ℕ) (hK : 1≤K) :
    (continuousValue K h M A - A*(1-h)*b/2)/(1+A/M+A/b) ≤ L := by
  let a := 1+A/M+A/b
  let c := A*(1-h)*b/2
  have ha : 0<a := by unfold a; positivity
  have hJ := genuine_uniform_clock_auxiliary_value_limit K hK hM.le hh0 hh hA
  have hN := trueSpanning_repair_upper (η:=1/2) (by norm_num) (by norm_num)
  have H : continuousValue K h M A ≤ a*L+c := by
    apply le_of_tendsto_of_tendsto hJ ((hL.const_mul a).add_const c)
    filter_upwards [hN,eventually_gt_atTop (0:ℕ), tendsto_natCast_atTop_atTop.eventually_ge_atTop M,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop b] with n Hn hn hMn hbn
    exact actual_spanning_inf_lower_comparison K hK hM hb hn hMn hbn hh0 hh.le hA Hn.1
  apply (div_le_iff₀ ha).mpr
  unfold a c at H
  nlinarith only [H]

#print axioms online_limit_upper
#print axioms online_limit_lower

theorem online_limit_compressed_brackets {L η δ M : ℝ} (hL : Tendsto trueSpanningExpectedValue atTop (𝓝 L))
    (hη : 0<η) (hη1 : η<1) (hδ : 0<δ) (hδη : δ≤η) (hM : 0<M) (K : ℕ) (hK : 1≤K) :
    let A := cStar/η
    let c := (1-δ)/(1-η)
    let lo := (continuousValue K (1-δ) M A - A*δ*M/2)/(1+A/M+A/M)
    let hi := continuousValue K (1-η) (c*M) A + A/(K+1)
    lo ≤ L ∧ L ≤ hi ∧
      hi-lo ≤ (c*(1+A/M+A/M)-1)*L+c*(A*δ*M/2)+A/(K+1) := by
  let A := cStar/η
  let c := (1-δ)/(1-η)
  let a := 1+A/M+A/M
  let d := A*δ*M/2
  let J := continuousValue K (1-δ) M A
  let J₀ := continuousValue K (1-η) (c*M) A
  let lo := (J-d)/a
  let hi := J₀+A/(K+1)
  change lo ≤ L ∧ L ≤ hi ∧ hi-lo ≤ (c*a-1)*L+c*d+A/(K+1)
  have hh₀ : 0<1-η := sub_pos.mpr hη1
  have hh : 1-η ≤ 1-δ := sub_le_sub_left hδη 1
  have hA0 : 0≤A := div_nonneg cStar_nonneg_repair hη.le
  have hc : 0<c := div_pos (hh₀.trans_le hh) hh₀
  have hc1 : 1≤c := (le_div_iff₀ hh₀).mpr (by simpa using hh)
  have ha : 0<a := by unfold a; positivity
  have ha1 : 1≤a := by unfold a; linarith only [div_nonneg hA0 hM.le]
  have hLo : lo≤L := by
    have H := online_limit_lower hL (h:=1-δ) (M:=M) (A:=A) (b:=M)
      (hh₀.le.trans hh) (sub_lt_self _ hδ) hM hM hA0 K hK
    have he : 1-(1-δ)=δ := by ring
    rw [he] at H
    exact H
  have hHi : L≤hi := by
    have H := online_limit_upper hL hη hη1.le (M:=c*M) (mul_nonneg hc.le hM.le) K hK
    have he : cStar/(η*(K+1)) = A/(K+1) := by unfold A; rw [div_div]
    rw [he] at H
    exact H
  have hcomp : J₀≤c*J := actualControl_time_compression hh₀ hh hM.le hA0 K
  have hx : J = a*lo+d := by
    unfold lo
    field_simp [ha.ne']
    <;> ring
  have hca : 0 ≤ c*a-1 := sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hc1 ha1)
  have hxx := mul_le_mul_of_nonneg_left hLo hca
  exact ⟨hLo,hHi,by unfold hi; rw [hx] at hcomp; nlinarith only [hcomp,hxx]⟩

theorem actualOnline_brackets_arbitrarily_narrow {L : ℝ}
    (hL : Tendsto trueSpanningExpectedValue atTop (𝓝 L)) (ε : ℝ) (hε : 0<ε) :
    ∃ (η δ M : ℝ) (K : ℕ), 0<η ∧ η<1 ∧ 0<δ ∧ δ≤η ∧ 0<M ∧ 1≤K ∧
      let A := cStar/η
      let c := (1-δ)/(1-η)
      let lo := (continuousValue K (1-δ) M A-A*δ*M/2)/(1+A/M+A/M)
      let hi := continuousValue K (1-η) (c*M) A+A/(K+1)
      lo≤L ∧ L≤hi ∧ hi-lo<ε := by
  obtain ⟨B,hB,he⟩ := trueSpanning_nonnegative_bounded_eventually
  have hLB : L≤B := le_of_tendsto hL (he.mono (fun _ h => h.2))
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
  obtain ⟨hlo,hhi,hwidth⟩ := online_limit_compressed_brackets hL hη hη1 hδ hδη hM K hK
  refine ⟨η,δ,M,K,hη,hη1,hδ,hδη,hM,hK,hlo,hhi,?_⟩
  have hcoef : 0≤c*(1+A/M+A/M)-1 := by
    apply sub_nonneg.mpr
    apply one_le_mul_of_one_le_of_one_le hc1
    linarith only [div_nonneg hA0 hM.le]
  have hW := mul_le_mul_of_nonneg_left hLB hcoef
  have h₁ : (c-1)*B ≤ ε/16 := by
    calc
      _ ≤ (2*η)*B := mul_le_mul_of_nonneg_right hcη hB.le
      _ ≤ (2*(ε/(32*(B+1))))*B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hηε (by norm_num)) hB.le
      _ ≤ _ := by
        have hd : 0 < 32*(B+1) := by positivity
        field_simp [hd.ne']
        nlinarith
  have h₂ : c*(2*(A/M)*B) ≤ ε/16 := by
    calc
      _ ≤ 2*(2*(A/M)*B) := mul_le_mul_of_nonneg_right hc2 (by positivity)
      _ ≤ 2*(2*(ε/(64*(B+1)))*B) := by gcongr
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
  exact hwidth.trans_lt (by nlinarith only [hW,h₁,h₂,h₃,hAK,hε])

#print axioms actualOnline_brackets_arbitrarily_narrow

theorem actualOnlineSpanning_convergence_and_enclosure :
    ∃ L : ℝ, 0≤L ∧ Tendsto trueSpanningExpectedValue atTop (𝓝 L) ∧
      ∀ ε>0, ∃ (η δ M : ℝ) (K : ℕ), 0<η ∧ η<1 ∧ 0<δ ∧ δ≤η ∧ 0<M ∧ 1≤K ∧
        let A := cStar/η
        let c := (1-δ)/(1-η)
        let lo := (continuousValue K (1-δ) M A-A*δ*M/2)/(1+A/M+A/M)
        let hi := continuousValue K (1-η) (c*M) A+A/(K+1)
        lo≤L ∧ L≤hi ∧ hi-lo<ε := by
  obtain ⟨L,hL0,hL⟩ := actualOnlineSpanningValue_converges
  exact ⟨L,hL0,hL,actualOnline_brackets_arbitrarily_narrow hL⟩

#print axioms actualOnlineSpanning_convergence_and_enclosure
