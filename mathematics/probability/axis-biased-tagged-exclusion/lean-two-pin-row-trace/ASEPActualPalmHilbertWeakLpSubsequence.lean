import ASEPActualPalmBallisticFullResolventUniformZ
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualLpBoundedCoordinateSubsequence {ι:Type*} [Countable ι]
    (F:ℕ→lp (fun _:ι=>ℂ) 2) (B:ℝ) (hB:0≤B) (hF:∀n,‖F n‖≤B):
    ∃ (u:lp (fun _:ι=>ℂ) 2) (φ:ℕ→ℕ),StrictMono φ∧‖u‖≤B∧
      ∀i:ι,Tendsto (fun n=>F (φ n) i) atTop (𝓝 (u i)):=by
  let K:Set (ι→ℂ):={u|∀i,u i∈Metric.closedBall 0 B}
  have hK:IsCompact K:=isCompact_pi_infinite (fun _=>isCompact_closedBall _ _)
  have hFK:∀n,(F n:ι→ℂ)∈K:=by
    intro n i
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (lp.norm_apply_le_norm (by norm_num) (F n) i).trans (hF n)
  obtain ⟨u,hu,φ,hφ,hlim⟩:=hK.isSeqCompact.subseq_of_frequently_in (Filter.Eventually.of_forall hFK).frequently
  have hlimi:∀i:ι,Tendsto (fun n=>F (φ n) i) atTop (𝓝 (u i)):=(tendsto_pi_nhds.mp hlim)
  have hsum:(∑'i:ι,ENNReal.ofReal (‖u i‖^2))≤ENNReal.ofReal (B^2):=by
    rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le;intro S
    have ht:∀i∈S,Tendsto (fun n=>ENNReal.ofReal (‖F (φ n) i‖^2)) atTop (𝓝 (ENNReal.ofReal (‖u i‖^2))):=
      fun i _=>ENNReal.tendsto_ofReal ((hlimi i).norm.pow 2)
    apply le_of_tendsto (tendsto_finset_sum S ht)
    apply Filter.Eventually.of_forall
    intro n
    have he:ENNReal.ofReal (‖F (φ n)‖^2)=∑'i:ι,ENNReal.ofReal (‖F (φ n) i‖^2):=by
      rw [show ‖F (φ n)‖^2=∑'i:ι,‖F (φ n) i‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) (F (φ n)),
        ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (by simpa using (lp.memℓp (F (φ n))).summable (by norm_num))]
    exact (ENNReal.sum_le_tsum S).trans (by rw [←he];exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hF _) 2))
  have huFin:Summable fun i=>‖u i‖^2:=by
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum)
  let U:lp (fun _:ι=>ℂ) 2:=⟨u,memℓp_gen (by simpa using huFin)⟩
  have hU:‖U‖≤B:=by
    apply (sq_le_sq₀ (norm_nonneg _) hB).mp
    apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
    rw [show ‖U‖^2=∑'i:ι,‖u i‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) U,
      ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) huFin]
    exact hsum
  exact ⟨U,φ,hφ,hU,hlimi⟩

#print axioms actualLpBoundedCoordinateSubsequence
end
end ASEPTwoPin
