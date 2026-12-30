import ASEP1DRankCorrectedLimitIntegralDistance
import ASEPActualPalmMarkedAdaptivePointwiseLimit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 5000000
theorem rankCorrectedLimitBracket_subseq (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:ℕ→LineCylinderSpace)
    (R:ℕ→ℤ) (hR:∀n,0≤R n∧orderPhysicalSupport (R n) (F n).1)
    (Q:Lp ℝ 1 (palmMeasure ρ hρ hρ1))
    (hQ:Tendsto (fun n=>rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp (R n) L (hR n).1 hL hZ (F n) (hR n).2) atTop (𝓝 Q)):
    ∃r:ℕ→ℕ,StrictMono r∧∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,
      |markedLineCylinderAdaptedIntegral S (rankCorrectedLineCylinder S hS p hp (R (r n)) L (hR (r n)).1 hL hZ (F (r n)) (hR (r n)).2) t a-
        lineL1TimeIntegral true S Q t a|≤ε:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let A:=fun n=>rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp (R n) L (hR n).1 hL hZ (F n) (hR n).2
  let G:=fun n=>rankCorrectedLineCylinder S hS p hp (R n) L (hR n).1 hL hZ (F n) (hR n).2
  let δ:=fun n:ℕ=>(1/2:ℝ)^n
  have hd:∀n,0<δ n:=fun n=>by unfold δ;positivity
  have hNorm:Tendsto (fun n=>‖A n-Q‖) atTop (𝓝 0):=by simpa using (hQ.sub (tendsto_const_nhds (x:=Q))).norm
  have hA:∀n:ℕ,∃N:ℕ,∀m≥N,‖A m-Q‖<δ n^2/((n:ℝ)+1):=by
    intro n
    exact eventually_atTop.mp (hNorm.eventually (eventually_lt_nhds (by positivity:0<δ n^2/((n:ℝ)+1))))
  choose N HN using hA
  let r:ℕ→ℕ:=fun n=>Nat.rec (N 0) (fun n x=>max (x+1) (N (n+1))) n
  have hstep:∀n,r n<r (n+1):=fun n=>lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hmono:StrictMono r:=strictMono_nat_of_lt_succ hstep
  have hrN:∀n,N n≤r n:=by intro n;cases n <;> first | exact le_rfl | exact le_max_right _ _
  let W:=fun n=>lineL1TimeIntegral true S (fun η=>|(G (r n)).1 η-Q η|) ((n+1:ℕ):NNReal)
  let E:=fun n:ℕ=>{a|δ n<W n a}
  have hW:∀n,Integrable (W n) μ∧(∫a,W n a∂μ)=((n+1:ℕ):ℝ)*‖A (r n)-Q‖∧
    ∀ᵐa∂μ,∀t≤((n+1:ℕ):NNReal),|markedLineCylinderAdaptedIntegral S (G (r n)) t a-lineL1TimeIntegral true S Q t a|≤W n a:=by
    intro n
    exact rankCorrectedLimitIntegral_distance S hS ρ hρ hρ1 p hp hpos (R (r n)) L (hR _).1 hL hZ (F _) (hR _).2 Q _
  have hE:∀n,μ (E n)≤ENNReal.ofReal (δ n):=by
    intro n
    have hI:Integrable (W n) μ:=(hW n).1
    have hN:∀a,0≤W n a:=by intro a;unfold W lineL1TimeIntegral;apply intervalIntegral.integral_nonneg (by positivity);intro v hv;exact abs_nonneg _
    have H:=mul_meas_ge_le_lintegral₀ (μ:=μ) (ENNReal.measurable_ofReal.comp_aemeasurable hI.aestronglyMeasurable.aemeasurable) (ENNReal.ofReal (δ n))
    simp only [Function.comp_apply] at H
    rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hN),(hW n).2.1] at H
    have Hm:μ (E n)≤μ {a|ENNReal.ofReal (δ n)≤ENNReal.ofReal (W n a)}:=measure_mono (fun a ha=>ENNReal.ofReal_le_ofReal ha.le)
    have Htot:ENNReal.ofReal (δ n)*μ (E n)≤ENNReal.ofReal ((δ n)^2):=by
      apply (mul_le_mul_left' Hm _).trans (H.trans _)
      apply ENNReal.ofReal_le_ofReal
      have H0:=HN n (r n) (hrN n)
      have hd0:0<(n:ℝ)+1:=by positivity
      push_cast
      linarith [(lt_div_iff₀ hd0).mp H0]
    have Hpos:ENNReal.ofReal (δ n)≠0:=by simp [(hd n).ne',ENNReal.ofReal_eq_zero,not_le.mpr (hd n)]
    have Hfin:ENNReal.ofReal (δ n)≠⊤:=ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_pow (hd n).le,pow_two] at Htot
    exact (ENNReal.mul_le_mul_left Hpos Hfin).mp Htot
  have HS:∑'n,μ (E n)≠⊤:=by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hE)
    simp_rw [δ,ENNReal.ofReal_pow (by norm_num:0≤(1/2:ℝ))]
    rw [ENNReal.tsum_geometric]
    have Hhalf:ENNReal.ofReal (1/2:ℝ)<1:=by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
    exact ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt Hhalf))
  have hWA:∀ᵐa∂μ,∀n,∀t≤((n+1:ℕ):NNReal),|markedLineCylinderAdaptedIntegral S (G (r n)) t a-lineL1TimeIntegral true S Q t a|≤W n a:=ae_all_iff.mpr (fun n=>(hW n).2.2)
  refine ⟨r,hmono,?_⟩
  filter_upwards [ae_eventually_notMem HS,hWA] with a ha hw
  intro T ε hε
  obtain ⟨J,hJ⟩:=eventually_atTop.mp ha
  obtain ⟨K,hK⟩:=exists_nat_ge T
  have hδ:Tendsto δ atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨P,hP⟩:=eventually_atTop.mp (hδ.eventually (eventually_lt_nhds hε))
  refine ⟨max J (max K P),fun n hn t ht=>?_⟩
  have hT:t≤((n+1:ℕ):NNReal):=ht.trans (hK.trans (by exact_mod_cast (show K≤n+1 by omega)))
  have hWn:W n a≤δ n:=le_of_not_gt (hJ n (by omega))
  exact ((hw n t hT).trans hWn).trans (hP n (by omega)).le
#print axioms rankCorrectedLimitBracket_subseq
end
end ASEP1D
