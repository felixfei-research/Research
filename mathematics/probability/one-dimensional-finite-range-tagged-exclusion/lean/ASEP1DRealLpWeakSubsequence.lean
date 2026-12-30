import ASEP1DRankResolventGradientLpUniform
import ASEPActualPalmHilbertWeakLpInner
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000

theorem realLpBoundedCoordinateSubsequence {ι:Type*} [Countable ι]
    (F:ℕ→lp (fun _:ι=>ℝ) 2) (B:ℝ) (hB:0≤B) (hF:∀n,‖F n‖≤B):
    ∃ (u:lp (fun _:ι=>ℝ) 2) (φ:ℕ→ℕ),StrictMono φ∧‖u‖≤B∧
      ∀i:ι,Tendsto (fun n=>F (φ n) i) atTop (𝓝 (u i)):=by
  let K:Set (ι→ℝ):={u|∀i,u i∈Metric.closedBall 0 B}
  have hK:IsCompact K:=isCompact_pi_infinite (fun _=>isCompact_closedBall _ _)
  have hFK:∀n,(F n:ι→ℝ)∈K:=by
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
  let U:lp (fun _:ι=>ℝ) 2:=⟨u,memℓp_gen (by simpa using huFin)⟩
  have hU:‖U‖≤B:=by
    apply (sq_le_sq₀ (norm_nonneg _) hB).mp
    apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
    rw [show ‖U‖^2=∑'i:ι,‖u i‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) U,
      ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) huFin]
    exact hsum
  exact ⟨U,φ,hφ,hU,hlimi⟩

#print axioms realLpBoundedCoordinateSubsequence
end
end ASEP1D
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEP1D
noncomputable section

theorem realLpFiniteTestInnerTendsto {ι:Type*} (F:ℕ→lp (fun _:ι=>ℝ) 2) (u v:lp (fun _:ι=>ℝ) 2)
    (hF:∀i:ι,Tendsto (fun n=>F n i) atTop (𝓝 (u i))) (S:Finset ι)
    (hV:∀i∉S,v i=0):
    Tendsto (fun n=>inner ℝ v (F n)) atTop (𝓝 (inner ℝ v u)):=by
  have he(w:lp (fun _:ι=>ℝ) 2):inner ℝ v w=∑i∈S,star (v i)*w i:=by
    rw [lp.inner_eq_tsum]
    simp_rw [RCLike.inner_apply]
    change (∑'i:ι,w i*star (v i))=_
    simp_rw [mul_comm (w _) (star (v _))]
    apply tsum_eq_sum
    intro i hi
    simp [hV i hi]
  simp_rw [he]
  exact tendsto_finset_sum S (fun i _=>tendsto_const_nhds.mul (hF i))

theorem realLpBoundedCoordinateWeak {ι:Type*} (F:ℕ→lp (fun _:ι=>ℝ) 2) (u:lp (fun _:ι=>ℝ) 2)
    (B:ℝ) (hB:0≤B) (hF:∀n,‖F n‖≤B) (hu:‖u‖≤B)
    (hCoord:∀i:ι,Tendsto (fun n=>F n i) atTop (𝓝 (u i))):
    ∀v:lp (fun _:ι=>ℝ) 2,Tendsto (fun n=>inner ℝ v (F n)) atTop (𝓝 (inner ℝ v u)):=by
  intro v
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ:=ε/(4*(B+1))
  have hδ:0<δ:=by unfold δ;positivity
  let V:=fun S:Finset ι=>(∑i∈S,lp.single 2 i (v i):lp (fun _:ι=>ℝ) 2)
  have hV:Tendsto V atTop (𝓝 v):=lp.hasSum_single (by norm_num) v
  have hh:=hV (Metric.ball_mem_nhds v hδ)
  obtain ⟨S,hS⟩:=eventually_atTop.mp hh
  have hdist:dist (V S) v<δ:=hS S le_rfl
  rw [dist_eq_norm] at hdist
  let W:=V S
  have hW:∀i∉S,W i=0:=by
    intro i hi
    have h:∀T:Finset ι,i∉T→(∑j∈T,lp.single 2 j (v j):lp (fun _:ι=>ℝ) 2) i=0:=by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert j T hj IH =>
        intro hJ
        rw [Finset.sum_insert hj,lp.coeFn_add,Pi.add_apply,IH (fun h=>hJ (Finset.mem_insert_of_mem h)),add_zero,lp.single_apply]
        have hij:i≠j:=fun he=>hJ (he.symm ▸ Finset.mem_insert_self j T)
        simp [Pi.single_eq_of_ne hij]
    exact h S hi
  have hwlim:=realLpFiniteTestInnerTendsto F u W hCoord S hW
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hwlim (ε/2) (by positivity)
  refine ⟨N,fun n hn=>?_⟩
  have h0:‖v-W‖<δ:=by rw [norm_sub_rev];exact hdist
  have h1:‖inner ℝ v (F n)-inner ℝ W (F n)‖≤‖v-W‖*B:=by
    rw [←inner_sub_left]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hF n) (norm_nonneg _))
  have h2:‖inner ℝ W u-inner ℝ v u‖≤‖v-W‖*B:=by
    rw [←inner_sub_left]
    exact (norm_inner_le_norm _ _).trans (by rw [norm_sub_rev W v];exact mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  have h3:‖inner ℝ W (F n)-inner ℝ W u‖<ε/2:=by simpa only [dist_eq_norm] using hN n hn
  have h4:‖v-W‖*B<ε/4:=by
    have hδB:‖v-W‖*(B+1)<ε/4:=by
      unfold δ at h0
      have H:0<4*(B+1):=by positivity
      have hh:‖v-W‖*(4*(B+1))<ε:=(lt_div_iff₀ H).mp h0
      nlinarith
    nlinarith [norm_nonneg (v-W)]
  rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (inner ℝ W (F n)) _).trans_lt
    (by have H:=norm_sub_le_norm_sub_add_norm_sub (inner ℝ W (F n)) (inner ℝ W u) (inner ℝ v u);linarith)

theorem realLpBoundedWeakSubsequence {ι:Type*} [Countable ι]
    (F:ℕ→lp (fun _:ι=>ℝ) 2) (B:ℝ) (hB:0≤B) (hF:∀n,‖F n‖≤B):
    ∃ (u:lp (fun _:ι=>ℝ) 2) (φ:ℕ→ℕ),StrictMono φ∧‖u‖≤B∧
      ∀v:lp (fun _:ι=>ℝ) 2,Tendsto (fun n=>inner ℝ v (F (φ n))) atTop (𝓝 (inner ℝ v u)):=by
  obtain ⟨u,φ,hφ,hu,hCoord⟩:=realLpBoundedCoordinateSubsequence F B hB hF
  exact ⟨u,φ,hφ,hu,realLpBoundedCoordinateWeak (F∘φ) u B hB (fun n=>hF (φ n)) hu hCoord⟩

#print axioms realLpFiniteTestInnerTendsto
#print axioms realLpBoundedCoordinateWeak
#print axioms realLpBoundedWeakSubsequence
end
end ASEP1D
