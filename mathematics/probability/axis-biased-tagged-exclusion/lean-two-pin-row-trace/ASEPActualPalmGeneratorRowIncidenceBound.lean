import ASEPActualPalmGeneratorRowNorm
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualCoefficientRowBoundSiteMark {ι:Type*} (I:Finset ι) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (z x:Site) (f:ι→Finset Site→ℂ) (R:ℝ) (hR:0≤R) (hf:actualCoefficientRowBound I f R):
    actualCoefficientRowBound I (fun i=>actualPalmBulkSiteOperator ρ z x (f i)) (8*R):=by
  intro B
  unfold actualPalmBulkSiteOperator
  split_ifs
  · simp;positivity
  · exact actualCoefficientRowBoundBulkMark I ρ hρ hρ1 _ _ f R hf B

theorem actualCoefficientRowBoundInsertionDifference {ι:Type*} (I:Finset ι) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (z x:Site) (f:ι→Finset Site→ℂ) (R:ℝ) (hR:0≤R) (hf:actualCoefficientRowBound I f R) (B:Finset Site):
    (∑i∈I,‖(Real.sqrt (ρ*(1-ρ)):ℂ)*actualPuncturedDifference z (actualPalmInsertionCoefficient (f i) B) x‖)≤2*R:=by
  unfold actualPuncturedDifference
  split_ifs with h
  · simp;positivity
  · have hx:x≠0:=fun he=>h (Or.inl he)
    have hy:x+z≠0:=fun he=>h (Or.inr (eq_neg_of_add_eq_zero_left he))
    simp only [actualPalmInsertionCoefficient,hx,hy,if_false]
    calc
      _≤∑i∈I,(‖f i (insert (squeezeSite (x+z)) B)‖+‖f i (insert (squeezeSite x) B)‖):=by
        apply Finset.sum_le_sum;intro i _
        rw [norm_mul]
        apply (mul_le_mul_of_nonneg_right (actualBernoulliScaleNormBound ρ hρ hρ1) (norm_nonneg _)).trans
        simpa using norm_sub_le (f i (insert (squeezeSite (x+z)) B)) (f i (insert (squeezeSite x) B))
      _≤2*R:=by rw [Finset.sum_add_distrib,two_mul];exact add_le_add (hf _) (hf _)

theorem actualCoefficientRowBoundRemainder {ι:Type*} (I:Finset ι) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (z x:Site) (f:ι→Finset Site→ℂ) (R:ℝ) (hR:0≤R) (hf:actualCoefficientRowBound I f R) (B:Finset Site):
    (∑i∈I,‖actualPalmBulkRowRemainder ρ z x (f i) B‖)≤10*R:=by
  unfold actualPalmBulkRowRemainder
  calc
    _≤∑i∈I,(‖actualPalmBulkSiteOperator ρ z x (f i) B‖+
      ‖(Real.sqrt (ρ*(1-ρ)):ℂ)*actualPuncturedDifference z (actualPalmInsertionCoefficient (f i) B) x‖):=Finset.sum_le_sum (fun i _=>norm_sub_le _ _)
    _≤8*R+2*R:=by
      rw [Finset.sum_add_distrib]
      exact add_le_add (actualCoefficientRowBoundSiteMark I ρ hρ hρ1 z x f R hR hf B)
        (actualCoefficientRowBoundInsertionDifference I ρ hρ hρ1 z x f R hR hf B)
    _=_:=by ring

theorem actualCoefficientRowBoundBoundary {ι:Type*} (I:Finset ι) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (a b:Site) (f:ι→Finset Site→ℂ) (R:ℝ) (hf:actualCoefficientRowBound I f R) (B:Finset Site):
    (∑i∈I,‖(Real.sqrt (ρ*(1-ρ)):ℂ)*(f i (insert a B)-f i (insert b B))‖)≤2*R:=by
  calc
    _≤∑i∈I,(‖f i (insert a B)‖+‖f i (insert b B)‖):=by
      apply Finset.sum_le_sum;intro i _
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_right (actualBernoulliScaleNormBound ρ hρ hρ1) (norm_nonneg _)).trans
      simpa using norm_sub_le (f i (insert a B)) (f i (insert b B))
    _≤2*R:=by rw [Finset.sum_add_distrib,two_mul];exact add_le_add (hf _) (hf _)

theorem actualPalmDirectionGeneratorRowBound {ι:Type*} (I:Finset ι) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (j:TaggedShiftKind) (V:ι→Finset Site) (f:ι→Finset Site→ℂ) (hF:∀i B,¬B⊆V i→f i B=0)
    (R:ℝ) (hR:0≤R) (hf:actualCoefficientRowBound I f R) (B:Finset Site):
    (∑i∈I,‖actualPalmDirectionGenerator ρ (V i) j (f i) B‖)≤(20*(B.card:ℝ)+6)*R:=by
  let z:=actualPalmDirection j
  let X:=actualPalmBulkAffectedSites B z
  unfold actualPalmDirectionGenerator
  have hrow (i:ι):
      (∑x∈actualPalmBulkAffectedSites (V i) (actualPalmDirection j),actualPalmBulkSiteOperator ρ (actualPalmDirection j) x (f i) B)=
      (∑x∈X,actualPalmBulkRowRemainder ρ z x (f i) B)+(Real.sqrt (ρ*(1-ρ)):ℂ)*(f i (insert (squeezeSite (-z)) B)-f i (insert (squeezeSite z) B)):=
    actualPalmBulkGeneratorRowFormula ρ (V i) z (actualPalmDirection_nonzero j) (f i) (hF i) B
  simp_rw [hrow]
  calc
    _≤∑i∈I,((∑x∈X,‖actualPalmBulkRowRemainder ρ z x (f i) B‖)+
      ‖(Real.sqrt (ρ*(1-ρ)):ℂ)*(f i (insert (squeezeSite (-z)) B)-f i (insert (squeezeSite z) B))‖+
      ‖actualPalmTaggedMarkOperator ρ j (f i) B‖):=by
      apply Finset.sum_le_sum;intro i _
      exact (norm_add_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)) _)
    _≤(X.card:ℝ)*(10*R)+2*R+4*R:=by
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      apply add_le_add
      · apply add_le_add
        · calc
            _≤∑x∈X,10*R:=Finset.sum_le_sum (fun x _=>actualCoefficientRowBoundRemainder I ρ hρ hρ1 z x f R hR hf B)
            _=_:=by simp
        · exact actualCoefficientRowBoundBoundary I ρ hρ hρ1 _ _ f R hf B
      · exact actualCoefficientRowBoundTagMark I ρ hρ hρ1 j f R hf B
    _≤(20*(B.card:ℝ)+6)*R:=by
      have hX:(X.card:ℝ)≤2*(B.card:ℝ):=by exact_mod_cast actualPalmBulkAffectedSitesCard B z
      nlinarith [mul_le_mul_of_nonneg_right hX (show 0≤10*R by positivity)]

#print axioms actualCoefficientRowBoundRemainder
#print axioms actualPalmDirectionGeneratorRowBound
end
end ASEPTwoPin
