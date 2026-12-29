import ASEPActualPalmWholeSkewSummation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualBallisticFiniteNormReal (D:Finset ℕ) (P:ℕ→ℂ) (K E Z:ℝ≥0∞)
    (hK:K≠⊤) (hE:E≠⊤) (hZ:Z≠⊤)
    (h:ENNReal.ofReal ((∑k∈D,‖P k‖)^2)≤K*E*Z):
    (∑k∈D,‖P k‖)≤Real.sqrt K.toReal*Real.sqrt (E.toReal*Z.toReal):=by
  have h0:0≤∑k∈D,‖P k‖:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have he:=ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK hE) hZ) h
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_mul] at he
  have hR:0≤Real.sqrt K.toReal*Real.sqrt (E.toReal*Z.toReal):=by positivity
  have hs:(Real.sqrt K.toReal*Real.sqrt (E.toReal*Z.toReal))^2=K.toReal*E.toReal*Z.toReal:=by
    rw [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg,Real.sq_sqrt (by positivity)];ring
  nlinarith [sq_nonneg ((∑k∈D,‖P k‖)-Real.sqrt K.toReal*Real.sqrt (E.toReal*Z.toReal))]

theorem actualBallisticNormSumAdd (D:Finset ℕ) (P Q:ℕ→ℂ):
    (∑k∈D,‖P k+Q k‖)≤(∑k∈D,‖P k‖)+(∑k∈D,‖Q k‖):=by
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _=>norm_add_le _ _)

theorem actualBallisticNormSumMul (D:Finset ℕ) (P:ℕ→ℂ) (c:ℂ):
    (∑k∈D,‖c*P k‖)=‖c‖*(∑k∈D,‖P k‖):=by
  simp_rw [norm_mul,Finset.mul_sum]

theorem actualBallisticNormSumSub (D:Finset ℕ) (P Q:ℕ→ℂ):
    (∑k∈D,‖P k-Q k‖)≤(∑k∈D,‖P k‖)+(∑k∈D,‖Q k‖):=by
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _=>norm_sub_le _ _)

#print axioms actualBallisticFiniteNormReal
#print axioms actualBallisticNormSumAdd
#print axioms actualBallisticNormSumMul
#print axioms actualBallisticNormSumSub
end
end ASEPTwoPin
