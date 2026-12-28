import ASEPActualConveyorSkewL2Extension
open Finset BigOperators ENNReal MeasureTheory Set Filter
namespace ASEPTwoPin
noncomputable section

theorem actualProjection_homogeneous (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (B:Finset Site) (hc:B.card≠n):
    actualCloudMomentumProjection n hn δ g hg B=0:=by unfold actualCloudMomentumProjection;rw [dif_neg hc]

theorem actualProjection_l2 (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖actualCloudMomentumProjection n hn δ g hg B‖^2:=by
  have hh:homogeneousSqMass n g≤ENNReal.ofReal (∑' B,‖g B‖^2):=by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hg]
    unfold homogeneousSqMass
    apply ENNReal.tsum_le_tsum;intro B;split_ifs <;> simp
  have ht:homogeneousSqMass n (actualCloudMomentumProjection n hn δ g hg)≠⊤:=
    ne_of_lt ((actualProjectedMassContraction n hn δ g hg).trans_lt (hh.trans_lt ENNReal.ofReal_lt_top))
  have hs:(∑' B,ENNReal.ofReal (‖actualCloudMomentumProjection n hn δ g hg B‖^2))≠⊤:=by
    have he: (∑' B,ENNReal.ofReal (‖actualCloudMomentumProjection n hn δ g hg B‖^2))=homogeneousSqMass n (actualCloudMomentumProjection n hn δ g hg):=by
      unfold homogeneousSqMass
      apply tsum_congr;intro B;split_ifs with hc
      · rfl
      · simp [actualProjection_homogeneous n hn δ g hg B hc]
    rw [he];exact ht
  simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hs

#print axioms actualProjection_l2
end
end ASEPTwoPin
