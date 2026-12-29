import ASEPFiniteRangeMarkedCylinderMartingaleMaximal
import ASEPActualPalmMarkedEnergyCauchyPathSubsequence
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeMarkedEnergyCauchyPathSubsequence (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hReal:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (hC:∀ε:ℝ,0<ε→∃N:ℕ,∀m≥N,∀n≥N,actualPalmGraphEnergy
      ((actualPalmCylinderLp (V m) (g m) (hg m),asepFiniteRangeCylinderGeneratorLp ρ D p (V m) (g m) (hg m))-
       (actualPalmCylinderLp (V n) (g n) (hg n),asepFiniteRangeCylinderGeneratorLp ρ D p (V n) (g n) (hg n)))<ε):
    ∃r:ℕ→ℕ,StrictMono r∧
      ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀ᶠn:ℕ in atTop,∀t:NNReal,t≤(n+1:ℕ)→
        |asepFiniteRangeMarkedEnvMartingale D ρ p (V (r (n+1))) (g (r (n+1))) t a-
          asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) t a|≤(1/2:ℝ)^n:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let q:=fun n=>(actualPalmCylinderLp (V n) (g n) (hg n),asepFiniteRangeCylinderGeneratorLp ρ D p (V n) (g n) (hg n))
  let δ:=fun n:ℕ=>(1/2:ℝ)^n
  have hd:∀n,0<δ n:=fun n=>by unfold δ;positivity
  have hA:∀n:ℕ,∃N:ℕ,∀m≥N,∀k≥N,actualPalmGraphEnergy (q m-q k)<(δ n)^3/(2*((n:ℝ)+1)):=fun n=>hC _ (by positivity)
  choose N HN using hA
  let r:ℕ→ℕ:=fun n=>Nat.rec (N 0) (fun n x=>max (x+1) (N (n+1))) n
  have hr:N 0=r 0:=rfl
  have hstep:∀n,r n<r (n+1):=fun n=>lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hmono:StrictMono r:=strictMono_nat_of_lt_succ hstep
  have hrN:∀n,N n≤r n:=by
    intro n;cases n with
    | zero=>exact le_of_eq hr
    | succ n=>exact le_max_right _ _
  refine ⟨r,hmono,?_⟩
  let E:=fun n:ℕ=>{a | ∃t:NNReal,t≤(n+1:ℕ)∧δ n < |asepFiniteRangeMarkedEnvMartingale D ρ p (V (r (n+1))) (g (r (n+1))) t a-
          asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) t a|}
  have hE:∀n,μ (E n)≤ENNReal.ofReal (δ n):=by
    intro n
    have HM:=asepFiniteRangeMarkedEnvMartingaleMaximalDistance D hD ρ hρ hρ1 p hp hpos
      (V (r (n+1))) (V (r n)) (g (r (n+1))) (g (r n)) (hg _) (hg _) (hReal _) (hReal _) ((n+1:ℕ):NNReal) (δ n) (hd n)
    apply HM.trans
    apply ENNReal.ofReal_le_ofReal
    change 2*((n+1:ℕ):ℝ)*actualPalmGraphEnergy (q (r (n+1))-q (r n))/(δ n)^2≤δ n
    have H:=HN n (r (n+1)) ((hrN n).trans (hstep n).le) (r n) (hrN n)
    have hDen:0<2*((n:ℝ)+1):=by positivity
    have H':2*((n:ℝ)+1)*actualPalmGraphEnergy (q (r (n+1))-q (r n))<(δ n)^3:=by linarith [(lt_div_iff₀ hDen).mp H]
    apply (div_le_iff₀ (sq_pos_of_pos (hd n))).mpr
    push_cast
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

#print axioms asepFiniteRangeMarkedEnergyCauchyPathSubsequence
end
end ASEPTwoPin
