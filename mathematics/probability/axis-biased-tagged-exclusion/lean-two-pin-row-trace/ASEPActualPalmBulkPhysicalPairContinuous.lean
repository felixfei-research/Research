import ASEPActualPalmHomogeneousGraphContinuous
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualSquareSummableOfENNReal {ι:Type*} (f:ι→ℂ)
    (hf:(∑'i,ENNReal.ofReal (‖f i‖^2))≠⊤):Summable (fun i=>‖f i‖^2):=by
  let q:ι→NNReal:=fun i=>‖f i‖₊^2
  have hq:Summable q:=ENNReal.tsum_coe_ne_top_iff_summable.mp (by
    simp only [q,ENNReal.coe_nnreal_eq,NNReal.coe_pow,coe_nnnorm];exact hf)
  simpa only [q,NNReal.coe_pow,coe_nnnorm] using NNReal.summable_coe.mpr hq

def actualSampleLpLinear {ι:Type*} (F:ι→GlobalCloudL2→L[ℂ] ℂ)
    (hF:∀f:GlobalCloudL2,(∑'i,ENNReal.ofReal (‖F i f‖^2))≠⊤):GlobalCloudL2→ₗ[ℂ] lp (fun _:ι=>ℂ) 2 where
  toFun f:=⟨fun i=>F i f,memℓp_gen (by simpa using actualSquareSummableOfENNReal _ (hF f))⟩
  map_add' f g:=by
    apply lp.ext;funext i;change F i (f+g)=F i f+F i g;rw [map_add]
  map_smul' c f:=by
    apply lp.ext;funext i;change F i (c • f)=c • F i f;rw [map_smul]

def actualSampleLpCLM {ι:Type*} (F:ι→GlobalCloudL2→L[ℂ] ℂ) (C:ℝ) (hC:0≤C)
    (hF:∀f:GlobalCloudL2,(∑'i,ENNReal.ofReal (‖F i f‖^2))≤ENNReal.ofReal (C^2)*ENNReal.ofReal (‖f‖^2)):
    GlobalCloudL2→L[ℂ] lp (fun _:ι=>ℂ) 2:=
  let hf:=fun f=>ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (hF f)
  (actualSampleLpLinear F hf).mkContinuous C (fun f=>by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    rw [←ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),show ‖actualSampleLpLinear F hf f‖^2=∑'i,‖F i f‖^2 by
      simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) (actualSampleLpLinear F hf f),
      ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (actualSquareSummableOfENNReal _ (hf f)),mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
    exact hF f)

abbrev ActualBulkSampleIndex (n:ℕ) (v:Site):=ActualBulkChildPair n v × (Fin 2→ℤ)
abbrev ActualBulkSampleL2 (n:ℕ) (v:Site):=lp (fun _:ActualBulkSampleIndex n v=>ℂ) 2

def actualBulkChildSampleCoeff (n:ℕ) (v:Site) (a:ActualBulkSampleIndex n v):GlobalCloudL2→L[ℂ] ℂ:=
  actualPalmL2CoeffEval (jointShiftCloud a.2 a.1.val)

def actualBulkParentSampleCoeff (n:ℕ) (v:Site) (a:ActualBulkSampleIndex n v):GlobalCloudL2→L[ℂ] ℂ:=
  actualPalmL2CoeffEval (jointShiftCloud a.2 (a.1.val.erase v))-
    actualPalmL2CoeffEval (jointShiftCloud a.2 (a.1.val.erase (0,0)))

theorem actualHomogeneousMassLeNorm (n:ℕ) (f:GlobalCloudL2):homogeneousSqMass n f≤ENNReal.ofReal (‖f‖^2):=by
  rw [show ‖f‖^2=∑'B:Finset Site,‖f B‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) f,
    ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (actualReferenceVecL2 f)]
  unfold homogeneousSqMass
  apply ENNReal.tsum_le_tsum;intro B;split_ifs <;> simp

theorem actualBulkChildSampleEstimate (n:ℕ) (v:Site) (f:GlobalCloudL2):
    (∑'a:ActualBulkSampleIndex n v,ENNReal.ofReal (‖actualBulkChildSampleCoeff n v a f‖^2))≤
      ENNReal.ofReal ((Real.sqrt (n+1))^2)*ENNReal.ofReal (‖f‖^2):=by
  change (∑'a:ActualBulkChildPair n v × (Fin 2→ℤ),ENNReal.ofReal (‖f (jointShiftCloud a.2 a.1.val)‖^2))≤_
  rw [Real.sq_sqrt (by positivity),show (n:ℝ)+1=((n+1:ℕ):ℝ) by norm_cast,ENNReal.ofReal_natCast]
  exact (actualBulkAbsoluteChildMass n v f (actualReferenceVecL2 f)).trans (mul_le_mul_left' (actualHomogeneousMassLeNorm (n+1) f) _)

def actualBulkChildSampleCLM (n:ℕ) (v:Site):GlobalCloudL2→L[ℂ] ActualBulkSampleL2 n v:=
  actualSampleLpCLM (actualBulkChildSampleCoeff n v) (Real.sqrt (n+1)) (Real.sqrt_nonneg _) (actualBulkChildSampleEstimate n v)

theorem actualBulkParentSampleEstimate (n:ℕ) (v:Site) (hv:v≠0) (hvN:neighbor (0,0) v) (f:GlobalCloudL2):
    (∑'a:ActualBulkSampleIndex n v,ENNReal.ofReal (‖actualBulkParentSampleCoeff n v a f‖^2))≤
      ENNReal.ofReal ((Real.sqrt (32*n))^2)*ENNReal.ofReal (‖f‖^2):=by
  change (∑'a:ActualBulkSampleIndex n v,ENNReal.ofReal (‖f (jointShiftCloud a.2 (a.1.val.erase v))-f (jointShiftCloud a.2 (a.1.val.erase (0,0)))‖^2))≤_
  rw [Real.sq_sqrt (by positivity),show 32*(n:ℝ)=((32*n:ℕ):ℝ) by norm_cast,ENNReal.ofReal_natCast]
  exact (actualBulkAbsoluteParentMass n v hv hvN f).trans ((actualReferenceEnergy_le_mass n f).trans (mul_le_mul_left' (actualHomogeneousMassLeNorm n f) _))

def actualBulkParentSampleCLM (n:ℕ) (v:Site) (hv:v≠0) (hvN:neighbor (0,0) v):GlobalCloudL2→L[ℂ] ActualBulkSampleL2 n v:=
  actualSampleLpCLM (actualBulkParentSampleCoeff n v) (Real.sqrt (32*n)) (Real.sqrt_nonneg _) (actualBulkParentSampleEstimate n v hv hvN)

theorem actualBulkPhysicalPairInnerExact (n:ℕ) (v:Site) (hv:v≠0) (hvN:neighbor (0,0) v) (f g:GlobalCloudL2):
    actualBulkPhysicalPairing n v f g=inner ℂ (actualBulkChildSampleCLM n v g) (actualBulkParentSampleCLM n v hv hvN f):=by
  rw [lp.inner_eq_tsum]
  let h:=actualBulkAnchoredTermAbsSummable n v hv hvN f g (actualReferenceVecL2 g) (actualPalmReferenceEnergyFinite n f)
  unfold actualBulkPhysicalPairing
  change (∑' B:ActualBulkChildPair n v,∑'q:Fin 2→ℤ,actualBulkAnchoredTerm n v f g (B,q))=_
  rw [←h.of_norm.tsum_prod]
  apply tsum_congr
  intro a
  change _=inner ℂ (g (jointShiftCloud a.2 a.1.val)) (f (jointShiftCloud a.2 (a.1.val.erase v))-f (jointShiftCloud a.2 (a.1.val.erase (0,0))))
  rw [actualBulkAnchoredTerm,RCLike.inner_apply]
  change (starRingEnd ℂ) (g (jointShiftCloud a.2 a.1.val))*_= _
  ring

theorem actualBulkPhysicalPairContinuous (n:ℕ) (v:Site) (hv:v≠0) (hvN:neighbor (0,0) v):
    Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>actualBulkPhysicalPairing n v z.1 z.2):=by
  simp_rw [actualBulkPhysicalPairInnerExact n v hv hvN]
  exact ((actualBulkChildSampleCLM n v).continuous.comp continuous_snd).inner ((actualBulkParentSampleCLM n v hv hvN).continuous.comp continuous_fst)

#print axioms actualSquareSummableOfENNReal
#print axioms actualSampleLpCLM
#print axioms actualBulkPhysicalPairInnerExact
#print axioms actualBulkPhysicalPairContinuous
end
end ASEPTwoPin
