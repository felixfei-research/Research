import ASEPActualPalmHilbertWeakLpSubsequence
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualLpFiniteTestInnerTendsto {ι:Type*} (F:ℕ→lp (fun _:ι=>ℂ) 2) (u v:lp (fun _:ι=>ℂ) 2)
    (hF:∀i:ι,Tendsto (fun n=>F n i) atTop (𝓝 (u i))) (S:Finset ι)
    (hV:∀i∉S,v i=0):
    Tendsto (fun n=>inner ℂ v (F n)) atTop (𝓝 (inner ℂ v u)):=by
  have he(w:lp (fun _:ι=>ℂ) 2):inner ℂ v w=∑i∈S,star (v i)*w i:=by
    rw [lp.inner_eq_tsum]
    simp_rw [RCLike.inner_apply]
    change (∑'i:ι,w i*star (v i))=_
    simp_rw [mul_comm (w _) (star (v _))]
    apply tsum_eq_sum
    intro i hi
    simp [hV i hi]
  simp_rw [he]
  exact tendsto_finset_sum S (fun i _=>tendsto_const_nhds.mul (hF i))

theorem actualLpBoundedCoordinateWeak {ι:Type*} (F:ℕ→lp (fun _:ι=>ℂ) 2) (u:lp (fun _:ι=>ℂ) 2)
    (B:ℝ) (hB:0≤B) (hF:∀n,‖F n‖≤B) (hu:‖u‖≤B)
    (hCoord:∀i:ι,Tendsto (fun n=>F n i) atTop (𝓝 (u i))):
    ∀v:lp (fun _:ι=>ℂ) 2,Tendsto (fun n=>inner ℂ v (F n)) atTop (𝓝 (inner ℂ v u)):=by
  intro v
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ:=ε/(4*(B+1))
  have hδ:0<δ:=by unfold δ;positivity
  let V:=fun S:Finset ι=>(∑i∈S,lp.single 2 i (v i):lp (fun _:ι=>ℂ) 2)
  have hV:Tendsto V atTop (𝓝 v):=lp.hasSum_single (by norm_num) v
  have hh:=hV (Metric.ball_mem_nhds v hδ)
  obtain ⟨S,hS⟩:=eventually_atTop.mp hh
  have hdist:dist (V S) v<δ:=hS S le_rfl
  rw [dist_eq_norm] at hdist
  let W:=V S
  have hW:∀i∉S,W i=0:=by
    intro i hi
    have h:∀T:Finset ι,i∉T→(∑j∈T,lp.single 2 j (v j):lp (fun _:ι=>ℂ) 2) i=0:=by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert j T hj IH =>
        intro hJ
        rw [Finset.sum_insert hj,lp.coeFn_add,Pi.add_apply,IH (fun h=>hJ (Finset.mem_insert_of_mem h)),add_zero,lp.single_apply]
        have hij:i≠j:=fun he=>hJ (he.symm ▸ Finset.mem_insert_self j T)
        simp [Pi.single_eq_of_ne hij]
    exact h S hi
  have hwlim:=actualLpFiniteTestInnerTendsto F u W hCoord S hW
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hwlim (ε/2) (by positivity)
  refine ⟨N,fun n hn=>?_⟩
  have h0:‖v-W‖<δ:=by rw [norm_sub_rev];exact hdist
  have h1:‖inner ℂ v (F n)-inner ℂ W (F n)‖≤‖v-W‖*B:=by
    rw [←inner_sub_left]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hF n) (norm_nonneg _))
  have h2:‖inner ℂ W u-inner ℂ v u‖≤‖v-W‖*B:=by
    rw [←inner_sub_left]
    exact (norm_inner_le_norm _ _).trans (by rw [norm_sub_rev W v];exact mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  have h3:‖inner ℂ W (F n)-inner ℂ W u‖<ε/2:=by simpa only [dist_eq_norm] using hN n hn
  have h4:‖v-W‖*B<ε/4:=by
    have hδB:‖v-W‖*(B+1)<ε/4:=by
      unfold δ at h0
      have H:0<4*(B+1):=by positivity
      have hh:‖v-W‖*(4*(B+1))<ε:=(lt_div_iff₀ H).mp h0
      nlinarith
    nlinarith [norm_nonneg (v-W)]
  rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (inner ℂ W (F n)) _).trans_lt
    (by have H:=norm_sub_le_norm_sub_add_norm_sub (inner ℂ W (F n)) (inner ℂ W u) (inner ℂ v u);linarith)

theorem actualLpBoundedWeakSubsequence {ι:Type*} [Countable ι]
    (F:ℕ→lp (fun _:ι=>ℂ) 2) (B:ℝ) (hB:0≤B) (hF:∀n,‖F n‖≤B):
    ∃ (u:lp (fun _:ι=>ℂ) 2) (φ:ℕ→ℕ),StrictMono φ∧‖u‖≤B∧
      ∀v:lp (fun _:ι=>ℂ) 2,Tendsto (fun n=>inner ℂ v (F (φ n))) atTop (𝓝 (inner ℂ v u)):=by
  obtain ⟨u,φ,hφ,hu,hCoord⟩:=actualLpBoundedCoordinateSubsequence F B hB hF
  exact ⟨u,φ,hφ,hu,actualLpBoundedCoordinateWeak (F∘φ) u B hB (fun n=>hF (φ n)) hu hCoord⟩

#print axioms actualLpFiniteTestInnerTendsto
#print axioms actualLpBoundedCoordinateWeak
#print axioms actualLpBoundedWeakSubsequence
end
end ASEPTwoPin
