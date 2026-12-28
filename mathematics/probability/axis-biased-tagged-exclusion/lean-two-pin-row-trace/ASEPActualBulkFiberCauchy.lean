import ASEPActualBulkPairGradient
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem actualCountableComplexPairCauchy {ι:Type*} (f g:ι→ℂ)
    (hf:Summable fun i=>‖f i‖^2) (hg:Summable fun i=>‖g i‖^2):
    Summable (fun i=>star (g i)*f i) ∧
      ‖∑' i,star (g i)*f i‖^2≤(∑' i,‖g i‖^2)*(∑' i,‖f i‖^2):=by
  have hs:Summable fun i=>‖g i‖*‖f i‖:=by
    apply Summable.of_nonneg_of_le (fun _=>by positivity) (fun i=>?_ ) ((hg.add hf).mul_left (1/2))
    dsimp;nlinarith [sq_nonneg (‖g i‖-‖f i‖)]
  have hnorm:Summable fun i=>‖star (g i)*f i‖:=by simpa only [norm_mul,norm_star] using hs
  refine ⟨hnorm.of_norm,?_⟩
  have hgs:0≤∑' i,‖g i‖^2:=tsum_nonneg fun _=>sq_nonneg _
  have hfs:0≤∑' i,‖f i‖^2:=tsum_nonneg fun _=>sq_nonneg _
  have h:(∑' i,‖g i‖*‖f i‖)≤Real.sqrt (∑' i,‖g i‖^2)*Real.sqrt (∑' i,‖f i‖^2):=by
    apply hs.tsum_le_of_sum_le
    intro s
    apply (Real.sum_mul_le_sqrt_mul_sqrt s (fun i=>‖g i‖) (fun i=>‖f i‖)).trans
    exact mul_le_mul (Real.sqrt_le_sqrt (hg.sum_le_tsum s (fun _ _=>sq_nonneg _))) (Real.sqrt_le_sqrt (hf.sum_le_tsum s (fun _ _=>sq_nonneg _))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hh:=norm_tsum_le_tsum_norm hnorm
  simp only [norm_mul,norm_star] at hh
  have hb:=hh.trans h
  have hsq:‖∑' i,star (g i)*f i‖^2≤(Real.sqrt (∑' i,‖g i‖^2)*Real.sqrt (∑' i,‖f i‖^2))^2:=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hb
  rwa [mul_pow,Real.sq_sqrt hgs,Real.sq_sqrt hfs] at hsq

def actualBulkFiberPair (n:ℕ) (v:Site) (f g:Finset Site→ℂ):ℂ:=
  ∑' B:ActualBulkChildPair n v,star (g B.val)*(f (B.val.erase v)-f (B.val.erase (0,0)))

theorem actualBulkFiberPair_bound (n:ℕ) (v:Site) (hv:v≠(0,0)) (hvN:neighbor (0,0) v)
    (f g:Finset Site→ℂ) (hf:actualFiberEnergy n f≠⊤) (hg:actualFiberPairSq (n+1) g v≠⊤):
    ENNReal.ofReal (‖actualBulkFiberPair n v f g‖^2)≤actualFiberPairSq (n+1) g v*actualFiberEnergy n f:=by
  let U:=fun B:ActualBulkChildPair n v=>f (B.val.erase v)-f (B.val.erase (0,0))
  let V:=fun B:ActualBulkChildPair n v=>g B.val
  have hUm:(∑' B,ENNReal.ofReal (‖U B‖^2))≤actualFiberEnergy n f:=actualBulkParentGradientMass n v hv hvN f
  have hVm:(∑' B,ENNReal.ofReal (‖V B‖^2))=actualFiberPairSq (n+1) g v:=actualBulkChildPairMass n v hv g
  have hU:Summable fun B=>‖U B‖^2:=by
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal (ne_top_of_le_ne_top hf hUm)
  have hV:Summable fun B=>‖V B‖^2:=by
    have hfin:(∑' B:ActualBulkChildPair n v,ENNReal.ofReal (‖V B‖^2))≠⊤:=by rwa [hVm]
    have h:=ENNReal.summable_toReal hfin
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using h
  have h:=actualCountableComplexPairCauchy U V hU hV
  apply (ENNReal.ofReal_le_ofReal h.2).trans
  rw [ENNReal.ofReal_mul (tsum_nonneg fun _=>sq_nonneg _),ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hU,ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hV,hVm]
  exact mul_le_mul_left' hUm _

#print axioms actualBulkFiberPair_bound
end
end ASEPTwoPin
