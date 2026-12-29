import ASEPActualPalmMergedDriftRowBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3500000

def ActualPalmUniformTestBound (n:ℕ) (P:ℕ→GlobalCloudL2→ℂ):Prop:=
  ∃C:ℝ,0≤C∧∀j u,(∀B,B.card≠n→u B=0)→‖P j u‖≤C*‖u‖

theorem actualPalmUniformTestBoundAdd (n:ℕ) (P Q:ℕ→GlobalCloudL2→ℂ)
    (hP:ActualPalmUniformTestBound n P) (hQ:ActualPalmUniformTestBound n Q):
    ActualPalmUniformTestBound n (fun j u=>P j u+Q j u):=by
  obtain ⟨A,hA,hP⟩:=hP
  obtain ⟨B,hB,hQ⟩:=hQ
  refine ⟨A+B,by positivity,fun j u hu=>(norm_add_le _ _).trans ?_⟩
  linarith [hP j u hu,hQ j u hu]

theorem actualPalmUniformTestBoundSub (n:ℕ) (P Q:ℕ→GlobalCloudL2→ℂ)
    (hP:ActualPalmUniformTestBound n P) (hQ:ActualPalmUniformTestBound n Q):
    ActualPalmUniformTestBound n (fun j u=>P j u-Q j u):=by
  obtain ⟨A,hA,hP⟩:=hP
  obtain ⟨B,hB,hQ⟩:=hQ
  refine ⟨A+B,by positivity,fun j u hu=>(norm_sub_le _ _).trans ?_⟩
  linarith [hP j u hu,hQ j u hu]

theorem actualPalmUniformTestBoundScale (n:ℕ) (P:ℕ→GlobalCloudL2→ℂ)
    (hP:ActualPalmUniformTestBound n P) (a:ℂ):
    ActualPalmUniformTestBound n (fun j u=>a*P j u):=by
  obtain ⟨A,hA,hP⟩:=hP
  refine ⟨‖a‖*A,by positivity,fun j u hu=>?_⟩
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hP j u hu) (norm_nonneg _)

theorem actualPalmUniformTestBoundConj (n:ℕ) (P:ℕ→GlobalCloudL2→ℂ)
    (hP:ActualPalmUniformTestBound n P):
    ActualPalmUniformTestBound n (fun j u=>star (P j u)):=by
  obtain ⟨A,hA,hP⟩:=hP
  exact ⟨A,hA,fun j u hu=>by simpa using hP j u hu⟩

theorem actualPalmUniformTestBoundOfEq (n:ℕ) (P Q:ℕ→GlobalCloudL2→ℂ)
    (h:∀j u,(∀B,B.card≠n→u B=0)→P j u=Q j u)
    (hQ:ActualPalmUniformTestBound n Q):
    ActualPalmUniformTestBound n P:=by
  obtain ⟨A,hA,hQ⟩:=hQ
  exact ⟨A,hA,fun j u hu=>by rw [h j u hu];exact hQ j u hu⟩

theorem actualPalmUniformGradeTestRight (ρ:ℝ) (v:Fin 2→ℝ) (n k:ℕ)
    (Q:GlobalCloudL2→GlobalCloudL2→ℂ) (hQ:ActualPalmGradePairBound ρ v n k Q)
    (f:ℕ→GlobalCloudL2) (hf:∀j B,B.card≠n→f j B=0)
    (B:ℝ≥0∞) (hB:B≠⊤) (hF:∀j,actualPalmGradeSeminormSq ρ v n (f j)≤B):
    ActualPalmUniformTestBound k (fun j u=>Q (f j) (actualPalmTotalShiftLaplacian u)):=by
  obtain ⟨C,hC,h⟩:=actualPalmFixedGradePairNormBound ρ v n k Q hQ B hB
  refine ⟨8*C,by positivity,fun j u hu=>?_⟩
  apply (h (f j) _ (hf j) (actualPalmTotalShiftLaplacianHomogeneous _ _ hu) (hF j)).trans
  exact (mul_le_mul_of_nonneg_left (actualPalmTotalShiftLaplacianNorm u) hC).trans_eq (by ring)

theorem actualPalmUniformGradeTestLeft (ρ:ℝ) (v:Fin 2→ℝ) (n k:ℕ)
    (Q:GlobalCloudL2→GlobalCloudL2→ℂ) (hQ:ActualPalmGradePairBound ρ v n k Q)
    (f:ℕ→GlobalCloudL2) (hf:∀j B,B.card≠k→f j B=0)
    (B:ℝ≥0∞) (hB:B≠⊤) (hF:∀j,actualPalmGradeSeminormSq ρ v k (f j)≤B):
    ActualPalmUniformTestBound n (fun j u=>Q (actualPalmTotalShiftLaplacian u) (f j)):=by
  obtain ⟨C,hC,h⟩:=actualPalmFixedGradePairNormBoundRight ρ v n k Q hQ B hB
  refine ⟨8*C,by positivity,fun j u hu=>?_⟩
  apply (h _ (f j) (actualPalmTotalShiftLaplacianHomogeneous _ _ hu) (hf j) (hF j)).trans
  exact (mul_le_mul_of_nonneg_left (actualPalmTotalShiftLaplacianNorm u) hC).trans_eq (by ring)

theorem actualPalmUniformBulkTestRight (n:ℕ) (v:Site) (hv:v≠0) (hvN:neighbor (0,0) v)
    (f:ℕ→GlobalCloudL2) (hf:∀j B,B.card≠n→f j B=0)
    (B:ℝ≥0∞) (hB:B≠⊤) (hF:∀j,complexExchangeEnergy n (f j)≤B):
    ActualPalmUniformTestBound (n+1) (fun j u=>actualBulkPhysicalPairing n v (f j) (actualPalmTotalShiftLaplacian u)):=by
  obtain ⟨C,hC,h⟩:=actualBulkPhysicalShiftTestUniform n v hv hvN B hB
  exact ⟨C,hC,fun j u hu=>(h (f j) u (hf j) hu).1 (hF j)⟩

theorem actualPalmUniformBulkTestLeft (n:ℕ) (v:Site) (hv:v≠0) (hvN:neighbor (0,0) v)
    (f:ℕ→GlobalCloudL2) (hf:∀j B,B.card≠n+1→f j B=0)
    (B:ℝ≥0∞) (hB:B≠⊤) (hF:∀j,complexExchangeEnergy (n+1) (f j)≤B):
    ActualPalmUniformTestBound n (fun j u=>actualBulkPhysicalPairing n v (actualPalmTotalShiftLaplacian u) (f j)):=by
  obtain ⟨C,hC,h⟩:=actualBulkPhysicalShiftTestUniform n v hv hvN B hB
  exact ⟨C,hC,fun j u hu=>(h u (f j) hu (hf j)).2 (hF j)⟩

#print axioms actualPalmUniformTestBoundAdd
#print axioms actualPalmUniformTestBoundSub
#print axioms actualPalmUniformTestBoundScale
#print axioms actualPalmUniformTestBoundConj
#print axioms actualPalmUniformTestBoundOfEq
#print axioms actualPalmUniformGradeTestRight
#print axioms actualPalmUniformGradeTestLeft
#print axioms actualPalmUniformBulkTestRight
#print axioms actualPalmUniformBulkTestLeft
end
end ASEPTwoPin
