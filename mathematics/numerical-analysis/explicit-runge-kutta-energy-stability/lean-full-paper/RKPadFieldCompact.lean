import RKPadFieldProperties
open Filter Set Metric
open scoped Topology BigOperators InnerProductSpace NNReal
namespace RKFullPaper
noncomputable section
variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]

theorem pad_field_compact (f : ℝ×E→E) (b : K→ℝ) (hF : HasCompactSupport f) (hB : HasCompactSupport b) :
    HasCompactSupport (padField f b) := by
  obtain ⟨R,hR⟩ := hF.isBounded.subset_closedBall (0:ℝ×E)
  obtain ⟨S,hS⟩ := hB.isBounded.subset_closedBall (0:K)
  have hsub : Function.support (padField f b) ⊆ closedBall 0 (max R 0 + max S 0) := by
    intro z hz
    have h1 : f (z.1,z.2.fst)≠0 := by intro hh; exact hz (by simp [padField,embed,hh])
    have h2 : b z.2.snd≠0 := by intro hh; exact hz (by simp [padField,embed,hh])
    have hR' : ‖(z.1,z.2.fst)‖≤R := by
      simpa using hR (subset_closure (show (z.1,z.2.fst) ∈ Function.support f from h1))
    have hS' : ‖z.2.snd‖≤S := by
      simpa using hS (subset_closure (show z.2.snd∈Function.support b from h2))
    rw [Prod.norm_def] at hR'
    have hR1 := (le_max_left ‖z.1‖ ‖z.2.fst‖).trans hR'
    have hR2 := (le_max_right ‖z.1‖ ‖z.2.fst‖).trans hR'
    have hP : ‖z.2‖≤max R 0+max S 0 := by
      have hs := WithLp.prod_norm_sq_eq_of_L2 z.2
      have hp1 := (hR2.trans (le_max_left R 0))
      have hp2 := (hS'.trans (le_max_left S 0))
      have hsq : ‖z.2‖^2 ≤ (max R 0+max S 0)^2 := by
        rw [hs]
        nlinarith only [mul_self_le_mul_self (norm_nonneg z.2.fst) hp1,mul_self_le_mul_self (norm_nonneg z.2.snd) hp2,mul_nonneg (le_max_right R 0) (le_max_right S 0)]
      exact le_of_sq_le_sq hsq (add_nonneg (le_max_right R 0) (le_max_right S 0))
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le (hR1.trans ((le_max_left R 0).trans (le_add_of_nonneg_right (le_max_right S 0)))) hP
  exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_closedBall)

theorem scaled_bump_small_lipschitz (ε : ℝ≥0) (hε : 0<(ε:ℝ)) :
    ∃ b : K→ℝ, ContDiff ℝ 1 b ∧ HasCompactSupport b ∧ b 0=1 ∧
      (∀ x,0≤b x) ∧ (∀ x,b x≤1) ∧ LipschitzWith ε b := by
  let ψ : ContDiffBump (0:K) := ⟨1/2,1,by norm_num,by norm_num⟩
  obtain ⟨C,hC⟩ := RKExactExtension.compact_contDiff_lipschitz (ψ : K→ℝ) ψ.contDiff ψ.hasCompactSupport
  let q : ℝ := (ε:ℝ)/(C+1)
  have hq : 0<q := div_pos hε (by positivity)
  let b : K→ℝ := fun x=>ψ (q • x)
  have hscale : (fun x : K=>q • x) = (q • ContinuousLinearMap.id ℝ K : K→L[ℝ]K) := rfl
  refine ⟨b,ψ.contDiff.comp (by fun_prop),?_,?_,fun _=>ψ.nonneg,fun _=>ψ.le_one,?_⟩
  · have hsub : Function.support b ⊆ closedBall 0 (1/q) := by
      intro x hx
      have hp : q • x∈Function.support ψ := hx
      rw [ψ.support_eq,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hq] at hp
      rw [mem_closedBall,dist_zero_right,le_div_iff₀ hq]
      nlinarith
    exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_closedBall)
  · dsimp [b]; rw [smul_zero]; exact ψ.one_of_mem_closedBall (mem_closedBall_self ψ.rIn_pos.le)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hC.dist_le_mul (q • x) (q • y)
    rw [Real.dist_eq,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hq] at h
    change |ψ (q • x)-ψ (q • y)| ≤ (ε:ℝ)*dist x y
    rw [dist_eq_norm]
    apply h.trans
    have hqC : (C:ℝ)*q ≤ ε := by
      dsimp [q]; rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0<(C:ℝ)+1)]; nlinarith [mul_nonneg C.coe_nonneg ε.coe_nonneg]
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hqC (norm_nonneg _)

end
end RKFullPaper
#print axioms RKFullPaper.pad_field_compact
#print axioms RKFullPaper.scaled_bump_small_lipschitz
