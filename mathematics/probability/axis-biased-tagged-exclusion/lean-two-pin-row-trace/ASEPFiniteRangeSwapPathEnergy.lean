import ASEPFiniteRangePhysicalArrowSwapContraction
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 500000

def asepFiniteRangePhysicalSwapNorm (f:GlobalCloudL2) (x y:Site):ℝ:=
  ‖actualCloudPermutationLp (Equiv.swap (squeezeSite x) (squeezeSite y)) f-f‖

theorem asepFiniteRangePhysicalSwapPathEnergy (A:Set Site) {x y:Site}
    (h:asepFiniteRangePuncturedReach A x y):
    ∃P:Finset (Site×Site), (∀e∈P,asepFiniteRangePuncturedStep A e.1 e.2)∧
      ∃C:ℝ,1≤C∧∀f,asepFiniteRangePhysicalSwapNorm f x y^2≤
        C*∑e∈P,asepFiniteRangePhysicalSwapNorm f e.1 e.2^2:=by
  induction h with
  | refl=>
    refine ⟨∅,by simp,1,le_rfl,fun f=>?_⟩
    unfold asepFiniteRangePhysicalSwapNorm
    rw [actualSwapLpNormSelf];simp
  | @tail b c h hb ih=>
    obtain ⟨P,hP,C,hC,H⟩:=ih
    let Q:=insert (b,c) P
    refine ⟨Q,?_,9*C,by linarith only [hC],fun f=>?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl|he
      · exact hb
      · exact hP e he
    let w:Site×Site→ℝ:=fun e=>asepFiniteRangePhysicalSwapNorm f e.1 e.2^2
    have hw:∀e,0≤w e:=fun e=>sq_nonneg _
    let E:=∑e∈Q,w e
    have hE:0≤E:=Finset.sum_nonneg fun _ _=>sq_nonneg _
    have hP0:∑e∈P,asepFiniteRangePhysicalSwapNorm f e.1 e.2^2≤E:=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _) (fun _ _ _=>sq_nonneg _)
    have hB:asepFiniteRangePhysicalSwapNorm f x b^2≤C*E:=(H f).trans (mul_le_mul_of_nonneg_left hP0 (by linarith only [hC]))
    have hD:asepFiniteRangePhysicalSwapNorm f b c^2≤C*E:=by
      have H':w (b,c)≤E:=Finset.single_le_sum (f:=w) (fun e _=>hw e) (show (b,c)∈Q from Finset.mem_insert_self _ _)
      exact H'.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hE)
    let r:=Real.sqrt (C*E)
    have hR:0≤r:=Real.sqrt_nonneg _
    have h1:asepFiniteRangePhysicalSwapNorm f x b≤r:=(Real.le_sqrt (norm_nonneg _) (mul_nonneg (by linarith only [hC]) hE)).mpr hB
    have h2:asepFiniteRangePhysicalSwapNorm f b c≤r:=(Real.le_sqrt (norm_nonneg _) (mul_nonneg (by linarith only [hC]) hE)).mpr hD
    have h3:asepFiniteRangePhysicalSwapNorm f x c≤3*r:=by
      unfold asepFiniteRangePhysicalSwapNorm at h1 h2 ⊢
      by_cases hxb:squeezeSite x=squeezeSite b
      · rw [hxb];linarith only [h2,hR]
      by_cases hbc:squeezeSite b=squeezeSite c
      · rw [←hbc];linarith only [h1,hR]
      by_cases hxc:squeezeSite x=squeezeSite c
      · rw [hxc,actualSwapLpNormSelf];exact mul_nonneg (by norm_num) hR
      exact actualSwapLpNormTriangle f _ _ _ hxb hbc hxc r hR h1 h2
    have hsq:=pow_le_pow_left₀ (norm_nonneg _) h3 2
    change _≤9*C*E
    apply hsq.trans_eq
    unfold r
    rw [mul_pow,Real.sq_sqrt (mul_nonneg (by linarith only [hC]) hE)]
    ring

#print axioms asepFiniteRangePhysicalSwapPathEnergy
end
end ASEPTwoPin
