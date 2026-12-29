import ASEPActualPalmDriftLogL2Bound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def actualPalmGradeSeminormSq (ρ:ℝ) (v:Fin 2→ℝ) (n:ℕ) (u:GlobalCloudL2):ℝ≥0∞:=
  complexExchangeEnergy n u+actualDegreeDriftLogMass n ρ v u

theorem actualPalmGradeSeminormSqL2Bound (ρ:ℝ) (v:Fin 2→ℝ) (n:ℕ) (u:GlobalCloudL2):
    actualPalmGradeSeminormSq ρ v n u≤
      ((32*n:ℕ)+ENNReal.ofReal (((|ρ| *∑j:Fin 2,|v j|)*(8+((n+1:ℕ):ℝ)))^2))*ENNReal.ofReal (‖u‖^2):=by
  unfold actualPalmGradeSeminormSq
  rw [add_mul]
  exact add_le_add (actualPalmReferenceEnergyLeNorm n u) (actualDegreeDriftLogMassL2Bound n ρ v u)

theorem actualPalmGradeSeminormSqFinite (ρ:ℝ) (v:Fin 2→ℝ) (n:ℕ) (u:GlobalCloudL2):
    actualPalmGradeSeminormSq ρ v n u≠⊤:=
  ne_top_of_le_ne_top (by finiteness) (actualPalmGradeSeminormSqL2Bound ρ v n u)

def ActualPalmGradePairBound (ρ:ℝ) (v:Fin 2→ℝ) (n k:ℕ) (Q:GlobalCloudL2→GlobalCloudL2→ℂ):Prop:=
  ∃C:ℝ≥0∞,C≠⊤∧∀u g:GlobalCloudL2,(∀B,B.card≠n→u B=0)→(∀B,B.card≠k→g B=0)→
    ENNReal.ofReal (‖Q u g‖^2)≤C*actualPalmGradeSeminormSq ρ v n u*actualPalmGradeSeminormSq ρ v k g

theorem actualPalmGradePairFromEnergy (ρ:ℝ) (v:Fin 2→ℝ) (n k:ℕ) (Q:GlobalCloudL2→GlobalCloudL2→ℂ)
    (C:ℝ≥0∞) (hC:C≠⊤)
    (h:∀u g:GlobalCloudL2,(∀B,B.card≠n→u B=0)→(∀B,B.card≠k→g B=0)→
      ENNReal.ofReal (‖Q u g‖^2)≤C*complexExchangeEnergy n u*complexExchangeEnergy k g):
    ActualPalmGradePairBound ρ v n k Q:=by
  refine ⟨C,hC,fun u g hu hg=>(h u g hu hg).trans ?_⟩
  unfold actualPalmGradeSeminormSq
  gcongr <;> exact le_self_add

theorem actualPalmGradePairAdd (ρ:ℝ) (v:Fin 2→ℝ) (n k:ℕ) (P Q:GlobalCloudL2→GlobalCloudL2→ℂ)
    (hP:ActualPalmGradePairBound ρ v n k P) (hQ:ActualPalmGradePairBound ρ v n k Q):
    ActualPalmGradePairBound ρ v n k (fun u g=>P u g+Q u g):=by
  obtain ⟨A,hA,hP⟩:=hP
  obtain ⟨B,hB,hQ⟩:=hQ
  refine ⟨2*(A+B),by finiteness,fun u g hu hg=>?_⟩
  have h:=actualNormSubSquareBound (P u g) (-Q u g)
  rw [sub_neg_eq_add,norm_neg] at h
  exact h.trans ((mul_le_mul_left' (add_le_add (hP u g hu hg) (hQ u g hu hg)) 2).trans_eq (by ring))

theorem actualPalmGradePairScale (ρ:ℝ) (v:Fin 2→ℝ) (n k:ℕ) (P:GlobalCloudL2→GlobalCloudL2→ℂ)
    (hP:ActualPalmGradePairBound ρ v n k P) (c:ℂ):
    ActualPalmGradePairBound ρ v n k (fun u g=>c*P u g):=by
  obtain ⟨A,hA,hP⟩:=hP
  refine ⟨ENNReal.ofReal (‖c‖^2)*A,by finiteness,fun u g hu hg=>?_⟩
  rw [norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  exact (mul_le_mul_left' (hP u g hu hg) _).trans_eq (by ring)

theorem actualPalmGradePairSub (ρ:ℝ) (v:Fin 2→ℝ) (n k:ℕ) (P Q:GlobalCloudL2→GlobalCloudL2→ℂ)
    (hP:ActualPalmGradePairBound ρ v n k P) (hQ:ActualPalmGradePairBound ρ v n k Q):
    ActualPalmGradePairBound ρ v n k (fun u g=>P u g-Q u g):=by
  have h:=actualPalmGradePairAdd ρ v n k P (fun u g=>(-1:ℂ)*Q u g) hP
    (actualPalmGradePairScale ρ v n k Q hQ (-1))
  simpa only [neg_mul,one_mul,sub_eq_add_neg] using h

theorem actualPalmGradePairCommon (ρ:ℝ) (v:Fin 2→ℝ) (n:ℕ) (a:Site):
    ActualPalmGradePairBound ρ v n (n+1) (actualPalmMergedPinPair ρ v a):=by
  refine ⟨actualCommonLowParentWeight n,by unfold actualCommonLowParentWeight;finiteness,fun u g hu hg=>?_⟩
  apply (actualPalmMergedPinFullWeightedBound n ρ v a u g hu hg (actualPalmReferenceEnergyFinite _ _)).trans
  unfold actualPalmGradeSeminormSq
  gcongr
  · exact le_add_self
  · exact le_self_add

#print axioms actualPalmGradeSeminormSqL2Bound
#print axioms actualPalmGradeSeminormSqFinite
#print axioms actualPalmGradePairFromEnergy
#print axioms actualPalmGradePairAdd
#print axioms actualPalmGradePairScale
#print axioms actualPalmGradePairSub
#print axioms actualPalmGradePairCommon
end
end ASEPTwoPin
