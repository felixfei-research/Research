import ASEPFiniteRangeMarkedAllTimeAdaptedRate
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedDoubleDyadicMeshEventuallyAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (N M:ℕ) (hM:0<M) (hsmall:(16*(∑i∈D,p i))/(M:ℝ)≤1/2):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀ᶠk:ℕ in atTop,
      a∉asepFiniteRangeMarkedDoubleMeshEvent D N (M*2^k):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let C:=16*(∑i∈D,p i)
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  let B:=2*(N:ℝ)*C^2/(M:ℝ)
  have hB:0≤B:=by positivity
  apply ae_eventually_notMem
  have H:∀k:ℕ,μ (asepFiniteRangeMarkedDoubleMeshEvent D N (M*2^k))≤ENNReal.ofReal B*(ENNReal.ofReal (1/2:ℝ))^k:=by
    intro k
    have hn:0<M*2^k:=Nat.mul_pos hM (by positivity)
    have hmk:(M:ℝ)≤((M*2^k:ℕ):ℝ):=by exact_mod_cast (show M≤M*2^k by exact Nat.le_mul_of_pos_right _ (by positivity))
    have hsmall':C/((M*2^k:ℕ):ℝ)≤1/2:=(div_le_div_of_nonneg_left hC (by positivity) hmk).trans hsmall
    apply (asepFiniteRangeMarkedDoubleMeshBound D ρ hρ hρ1 p hp N (M*2^k) hn hsmall').trans_eq
    rw [←ENNReal.ofReal_pow (by norm_num:0≤(1/2:ℝ)),←ENNReal.ofReal_mul hB]
    congr 1
    push_cast
    unfold B C
    rw [div_pow,one_pow]
    have hM':(M:ℝ)≠0:=by positivity
    have h2:(2:ℝ)^k≠0:=by positivity
    field_simp
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum H)
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  have Hhalf:ENNReal.ofReal (1/2:ℝ)<1:=by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt Hhalf)))

#print axioms asepFiniteRangeMarkedDoubleDyadicMeshEventuallyAE
end
end ASEPTwoPin
