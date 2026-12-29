import ASEPActualPalmMeanConveyorRP
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 600000

def actualFreeCloudLp (n:ℕ) (u:GlobalCloudL2):FreeTupleSequence n:=
  actualFreeTupleSeq n u (by simpa using (lp.memℓp u).summable (by norm_num))

theorem actualFreeCloudLpNormSq (n:ℕ) (u:GlobalCloudL2)
    (hu:∀B,B.card≠n→u B=0):
    ‖actualFreeCloudLp n u‖^2=‖u‖^2:=by
  have h:‖actualFreeCloudLp n u‖^2=∑'k,‖actualFreeCloudLp n u k‖^2:=by
    simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) (actualFreeCloudLp n u)
  have h':‖u‖^2=∑'B,‖u B‖^2:=by
    simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) u
  apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp
  rw [h,h',ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (by simpa using (lp.memℓp (actualFreeCloudLp n u)).summable (by norm_num)),
    ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (by simpa using (lp.memℓp u).summable (by norm_num))]
  change (∑' k:FreeTupleIndex n→ℤ,ENNReal.ofReal (‖tupleZeroExtension u (freeTupleIndexEquiv n k)‖^2))=_
  rw [freeTupleExtensionMass]
  unfold homogeneousSqMass
  apply tsum_congr;intro B
  by_cases hB:B.card=n
  · simp [hB]
  · simp [hB,hu B hB]

theorem actualFreeCloudLpAdd (n:ℕ) (u v:GlobalCloudL2):
    actualFreeCloudLp n (u+v)=actualFreeCloudLp n u+actualFreeCloudLp n v:=by
  unfold actualFreeCloudLp
  exact actualFreeTupleSeq_add n u v _ _

theorem actualFreeCloudLpScale (n:ℕ) (c:ℂ) (u:GlobalCloudL2):
    actualFreeCloudLp n (c • u)=c • actualFreeCloudLp n u:=by
  unfold actualFreeCloudLp
  exact actualFreeTupleSeq_scale n c u _

theorem actualFreeCloudLpSub (n:ℕ) (u v:GlobalCloudL2):
    actualFreeCloudLp n (u-v)=actualFreeCloudLp n u-actualFreeCloudLp n v:=by
  rw [sub_eq_add_neg,←neg_one_smul ℂ v,actualFreeCloudLpAdd,actualFreeCloudLpScale,neg_one_smul,←sub_eq_add_neg]

theorem actualFreeCloudLpInner (n:ℕ) (u v:GlobalCloudL2)
    (hu:∀B,B.card≠n→u B=0) (hv:∀B,B.card≠n→v B=0):
    inner ℂ (actualFreeCloudLp n v) (actualFreeCloudLp n u)=inner ℂ v u:=by
  have ha (c:ℂ):∀B,B.card≠n→(v+c • u:GlobalCloudL2) B=0:=by
    intro B hB
    change v B+c*u B=0
    rw [hu B hB,hv B hB,mul_zero,add_zero]
  have hs (c:ℂ):∀B,B.card≠n→(v-c • u:GlobalCloudL2) B=0:=by
    intro B hB
    change v B-c*u B=0
    rw [hu B hB,hv B hB,mul_zero,sub_zero]
  have hA:∀B,B.card≠n→(v+u:GlobalCloudL2) B=0:=by simpa using ha 1
  have hS:∀B,B.card≠n→(v-u:GlobalCloudL2) B=0:=by simpa using hs 1
  rw [inner_eq_sum_norm_sq_div_four (𝕜:=ℂ),inner_eq_sum_norm_sq_div_four (𝕜:=ℂ),
    ←actualFreeCloudLpAdd,←actualFreeCloudLpSub,
    ←actualFreeCloudLpScale,←actualFreeCloudLpSub,
    ←actualFreeCloudLpAdd,
    show ‖actualFreeCloudLp n (v+u)‖=‖v+u‖ from (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (actualFreeCloudLpNormSq n _ hA),
    show ‖actualFreeCloudLp n (v-u)‖=‖v-u‖ from (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (actualFreeCloudLpNormSq n _ hS),
    show ‖actualFreeCloudLp n (v-RCLike.I • u)‖=‖v-RCLike.I • u‖ from (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (actualFreeCloudLpNormSq n _ (hs RCLike.I)),
    show ‖actualFreeCloudLp n (v+RCLike.I • u)‖=‖v+RCLike.I • u‖ from (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (actualFreeCloudLpNormSq n _ (ha RCLike.I))]

#print axioms actualFreeCloudLpInner
end
end ASEPTwoPin
