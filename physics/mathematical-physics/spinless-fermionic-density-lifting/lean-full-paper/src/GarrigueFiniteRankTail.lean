import GarrigueBasisTailApproximation

noncomputable section
open scoped InnerProductSpace ENNReal Topology
open Set Filter
namespace GarrigueFull
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι:Type*} [DecidableEq ι]

theorem basisTail_uniform_finiteDim (b:HilbertBasis ι ℂ H) (S:Submodule ℂ H)
    [FiniteDimensional ℂ S] {ε:ℝ} (hε:0<ε) :
    ∃ s:Finset ι,∀ x∈S,‖basisTail b s x‖≤ε*‖x‖ := by
  classical
  letI : ProperSpace S := FiniteDimensional.proper ℂ S
  have hC : IsCompact ((fun x:S=>(x:H)) '' Metric.closedBall 0 1) :=
    (isCompact_closedBall (0:S) 1).image continuous_subtype_val
  obtain ⟨A,hA,hcover⟩:=Metric.totallyBounded_iff.mp hC.totallyBounded (ε/2) (by positivity)
  let a:=hA.toFinset
  choose z hz using fun y:H=>basisTail_small b y (show 0<ε/2 by positivity)
  let s:=a.biUnion z
  have hU (x:H) (hx:x∈S) (hxn:‖x‖≤1) : ‖basisTail b s x‖≤ε := by
    have hIn : x∈((fun x:S=>(x:H)) '' Metric.closedBall 0 1) := by
      refine ⟨⟨x,hx⟩,?_,rfl⟩
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hxn
    obtain ⟨y,hy,hxy⟩:=mem_iUnion₂.mp (hcover hIn)
    have hy' : y∈a := hA.mem_toFinset.mpr hy
    have hsub : z y⊆s := by
      intro i hi
      exact Finset.mem_biUnion.mpr ⟨y,hy',hi⟩
    have hD : ‖x-y‖<ε/2 := by simpa only [Metric.mem_ball,dist_eq_norm] using hxy
    have hT : ‖basisTail b s (x-y)‖≤‖x-y‖ := basisTail_norm_le b s _
    rw [basisTail_sub] at hT
    have hY := (basisTail_mono b hsub y).trans_lt (hz y)
    have hB : ‖basisTail b s x‖ ≤ ‖basisTail b s x-basisTail b s y‖+‖basisTail b s y‖ := by
      calc
        _ = ‖(basisTail b s x-basisTail b s y)+basisTail b s y‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith [hT.trans_lt hD,hY]
  refine ⟨s,fun x hx=>?_⟩
  by_cases h0:x=0
  · subst x
    have hh := basisTail_norm_le b s (0:H)
    simpa using hh
  let a : ℂ := (‖x‖:ℂ)⁻¹
  have hxn : ‖x‖>0 := norm_pos_iff.mpr h0
  have hApos : ‖a‖=‖x‖⁻¹ := by simp [a,Complex.norm_real,abs_of_nonneg (norm_nonneg _)]
  have hU1 : ‖a•x‖≤1 := by rw [norm_smul,hApos,inv_mul_cancel₀ hxn.ne']
  have hTmp:=hU (a•x) (S.smul_mem _ hx) hU1
  rw [basisTail_smul,norm_smul,hApos] at hTmp
  exact (div_le_iff₀ hxn).mp (by simpa only [div_eq_mul_inv,mul_comm] using hTmp)

theorem basisTail_bound_by_finiteProjection (b:HilbertBasis ι ℂ H) (S:Submodule ℂ H)
    [FiniteDimensional ℂ S] {ε:ℝ} (hε:0<ε) :
    ∃ s:Finset ι,∀ x:H,‖basisTail b s x‖^2≤
      2*‖x-S.starProjection x‖^2+2*ε^2*‖x‖^2 := by
  obtain ⟨s,hs⟩:=basisTail_uniform_finiteDim b S hε
  refine ⟨s,fun x=>?_⟩
  let y:=S.starProjection x
  have hy : y∈S := (S.orthogonalProjection x).property
  have hY := (hs y hy).trans (mul_le_mul_of_nonneg_left (S.norm_starProjection_apply_le x) hε.le)
  have hD := basisTail_norm_le b s (x-y)
  rw [basisTail_sub] at hD
  have hA : ‖basisTail b s x‖≤‖x-y‖+ε*‖x‖ := by
    have ht := norm_add_le (basisTail b s x-basisTail b s y) (basisTail b s y)
    rw [sub_add_cancel] at ht
    exact ht.trans (add_le_add hD hY)
  have ht:=pow_le_pow_left₀ (norm_nonneg _) hA 2
  nlinarith only [ht,sq_nonneg (‖x-y‖-ε*‖x‖)]

#print axioms basisTail_uniform_finiteDim
#print axioms basisTail_bound_by_finiteProjection
end GarrigueFull
