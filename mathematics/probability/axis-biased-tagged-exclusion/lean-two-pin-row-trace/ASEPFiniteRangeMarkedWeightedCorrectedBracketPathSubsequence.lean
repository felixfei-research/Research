import ASEPFiniteRangeMarkedWeightedCorrectedBracketMaximalDifference
import ASEPActualPalmMarkedCorrectedBracketPathSubsequence
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000
theorem asepFiniteRangeMarkedWeightedCorrectedBracketPathSubsequence (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:(ASEPFiniteRangeArrowL2 D))
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u)):
    ∃r:ℕ→ℕ,StrictMono r∧
      ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀ᶠn:ℕ in atTop,∀t:NNReal,t≤(n+1:ℕ)→
        |asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k (V (r (n+1))) (g (r (n+1))) t a-
          asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k (V (r n)) (g (r n)) t a|≤(1/2:ℝ)^n:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let G:=asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos
  let q:=fun n=>G (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))
  let A:=asepFiniteRangeWeightedRawTagArrowField ρ D p k
  let δ:=fun n:ℕ=>(1/2:ℝ)^n
  have hd:∀n,0<δ n:=fun n=>by unfold δ;positivity
  have hA:∀n:ℕ,∃e:ℝ,0<e∧∃N:ℕ,∀m≥N,∀l≥N,
      e*(‖A+q m‖^2+‖A+q l‖^2)+e⁻¹*‖q m-q l‖^2<(δ n)^2/((n:ℝ)+1):=
    fun n=>actualPalmMarkedArrowYoungTail A u q hU _ (by positivity)
  choose e he N HN using hA
  let r:ℕ→ℕ:=fun n=>Nat.rec (N 0) (fun n x=>max (x+1) (N (n+1))) n
  have hr:N 0=r 0:=rfl
  have hstep:∀n,r n<r (n+1):=fun n=>lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hmono:StrictMono r:=strictMono_nat_of_lt_succ hstep
  have hrN:∀n,N n≤r n:=by
    intro n;cases n with
    | zero=>exact le_of_eq hr
    | succ n=>exact le_max_right _ _
  refine ⟨r,hmono,?_⟩
  let E:=fun n:ℕ=>{a | ∃t:NNReal,t≤(n+1:ℕ)∧δ n < |asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k (V (r (n+1))) (g (r (n+1))) t a-
          asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k (V (r n)) (g (r n)) t a| }
  have hE:∀n,μ (E n)≤ENNReal.ofReal (δ n):=by
    intro n
    have HM:=asepFiniteRangeMarkedWeightedCorrectedBracketMaximalDifference D hD ρ hρ hρ1 p hp hpos k
      (V (r (n+1))) (V (r n)) (g (r (n+1))) (g (r n)) (hg _) (hg _) (hR _) (hR _) ((n+1:ℕ):NNReal) (e n) (δ n) (he n) (hd n)
    apply HM.trans
    apply ENNReal.ofReal_le_ofReal
    change ((n+1:ℕ):ℝ)*(e n*(‖A+q (r (n+1))‖^2+‖A+q (r n)‖^2)+ (e n)⁻¹*‖q (r (n+1))-q (r n)‖^2)/δ n≤δ n
    have H:=HN n (r (n+1)) ((hrN n).trans (hstep n).le) (r n) (hrN n)
    have hD:0<(n:ℝ)+1:=by positivity
    apply (div_le_iff₀ (hd n)).mpr
    push_cast
    have H':(e n*(‖A+q (r (n+1))‖^2+‖A+q (r n)‖^2)+(e n)⁻¹*‖q (r (n+1))-q (r n)‖^2)*((n:ℝ)+1)<(δ n)^2:=(lt_div_iff₀ hD).mp H
    nlinarith
  have HS:∑'n,μ (E n)≠⊤:=by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hE)
    simp_rw [δ,ENNReal.ofReal_pow (by norm_num:0≤(1/2:ℝ))]
    rw [ENNReal.tsum_geometric]
    have Hhalf:ENNReal.ofReal (1/2:ℝ)<1:=by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
    exact ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt Hhalf))
  filter_upwards [ae_eventually_notMem HS] with a ha
  filter_upwards [ha] with n hn
  intro t ht
  exact le_of_not_gt (fun h=>hn ⟨t,ht,h⟩)
#print axioms asepFiniteRangeMarkedWeightedCorrectedBracketPathSubsequence
end
end ASEPTwoPin
