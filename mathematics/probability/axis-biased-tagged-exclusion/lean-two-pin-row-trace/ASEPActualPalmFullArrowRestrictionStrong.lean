import ASEPActualPalmPlateauCompletedTagStrong
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmArrowRestrictionNormSq (g:ActualPalmArrowL2):
    ‖g‖^2=‖actualPalmBulkArrowRestriction g‖^2+∑k:Fin 4,‖actualPalmTagArrowRestriction k g‖^2:=by
  let U:=actualPalmBulkArrowRestriction g
  let T:=fun k:Fin 4=>actualPalmTagArrowRestriction k g
  have hS:Summable fun e:ActualPalmArrowIndex=>‖g e‖^2:=by simpa using (lp.memℓp g).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have hU:Summable fun e:Fin 4×Site×Finset Site=>‖U e‖^2:=by simpa using (lp.memℓp U).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have hT:∀k,Summable fun B:Finset Site=>‖T k B‖^2:=fun k=>by simpa using (lp.memℓp (T k)).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (by positivity)).mp
  rw [show ‖g‖^2=∑'e:ActualPalmArrowIndex,‖g e‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) g,
    ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hS,ENNReal.ofReal_add (sq_nonneg _) (by positivity),ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
  change _=ENNReal.ofReal (‖U‖^2)+∑k:Fin 4,ENNReal.ofReal (‖T k‖^2)
  rw [show ‖U‖^2=∑'e:Fin 4×Site×Finset Site,‖U e‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) U,ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hU]
  simp_rw [actualGlobalCloudL2_mass (T _)]
  change (∑'e:ActualPalmArrowIndex,ENNReal.ofReal (‖g e‖^2))=
    (∑'e:Fin 4×Site×Finset Site,ENNReal.ofReal (‖g (e.1,Sum.inl e.2.1,e.2.2)‖^2))+∑k:Fin 4,∑'B:Finset Site,ENNReal.ofReal (‖g (k,Sum.inr (),B)‖^2)
  rw [ENNReal.tsum_prod (f:=fun k (e:(Site⊕Unit)×Finset Site)=>ENNReal.ofReal (‖g (k,e)‖^2)),tsum_fintype,ENNReal.tsum_prod (f:=fun k (e:Site×Finset Site)=>ENNReal.ofReal (‖g (k,Sum.inl e.1,e.2)‖^2)),tsum_fintype,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [ENNReal.tsum_prod (f:=fun (m:Site⊕Unit) B=>ENNReal.ofReal (‖g (k,m,B)‖^2)),ENNReal.tsum_prod (f:=fun (x:Site) B=>ENNReal.ofReal (‖g (k,Sum.inl x,B)‖^2)),Summable.tsum_sum ENNReal.summable ENNReal.summable]
  rw [tsum_fintype (β:=Unit)]
  simp

theorem actualPalmFullArrowRestrictionStrong (g:ℕ→ActualPalmArrowL2) (u:ActualPalmArrowL2)
    (hbulk:Tendsto (fun i=>actualPalmBulkArrowRestriction (g i)) atTop (𝓝 (actualPalmBulkArrowRestriction u)))
    (htag:∀k:Fin 4,Tendsto (fun i=>actualPalmTagArrowRestriction k (g i)) atTop (𝓝 (actualPalmTagArrowRestriction k u))):
    Tendsto g atTop (𝓝 u):=by
  have hb:=((tendsto_iff_norm_sub_tendsto_zero.mp hbulk).pow 2)
  simp only [zero_pow (by norm_num:2≠0)] at hb
  have ht:∀k:Fin 4,Tendsto (fun i=>‖actualPalmTagArrowRestriction k (g i)-actualPalmTagArrowRestriction k u‖^2) atTop (𝓝 0):=by
    intro k
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (htag k)).pow 2
  have hsum:=tendsto_finset_sum Finset.univ (fun k _=>ht k)
  have H:=hb.add hsum
  simp only [Finset.sum_const_zero,add_zero] at H
  have hnorm:Tendsto (fun i=>‖g i-u‖^2) atTop (𝓝 0):=by
    apply H.congr'
    exact Eventually.of_forall (fun i=>by dsimp only;rw [actualPalmArrowRestrictionNormSq];simp only [map_sub])
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hnorm (ε^2) (by positivity)
  refine ⟨N,fun i hi=>?_⟩
  have hh:=hN i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)] at hh
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hh

#print axioms actualPalmArrowRestrictionNormSq
#print axioms actualPalmFullArrowRestrictionStrong
end
end ASEPTwoPin
