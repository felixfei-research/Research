import ASEPFiniteRangeGeneratorDegree
import ASEPActualPalmGeneratorRowIncidenceBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
theorem asepFiniteRangeDirectionGeneratorRowBound {ι:Type*} (I:Finset ι) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (z:Site) (hz:z≠0) (V:ι→Finset Site) (f:ι→Finset Site→ℂ) (hF:∀i B,¬B⊆V i→f i B=0)
    (R:ℝ) (hR:0≤R) (hf:actualCoefficientRowBound I f R) (B:Finset Site):
    (∑i∈I,‖asepFiniteRangeDirectionGenerator ρ (V i) z (f i) B‖)≤(20*(B.card:ℝ)+6)*R:=by
  let X:=actualPalmBulkAffectedSites B z
  unfold asepFiniteRangeDirectionGenerator
  have hrow (i:ι):
      (∑x∈actualPalmBulkAffectedSites (V i) z,actualPalmBulkSiteOperator ρ z x (f i) B)=
      (∑x∈X,actualPalmBulkRowRemainder ρ z x (f i) B)+(Real.sqrt (ρ*(1-ρ)):ℂ)*(f i (insert (squeezeSite (-z)) B)-f i (insert (squeezeSite z) B)):=
    actualPalmBulkGeneratorRowFormula ρ (V i) z (hz) (f i) (hF i) B
  simp_rw [hrow]
  calc
    _≤∑i∈I,((∑x∈X,‖actualPalmBulkRowRemainder ρ z x (f i) B‖)+
      ‖(Real.sqrt (ρ*(1-ρ)):ℂ)*(f i (insert (squeezeSite (-z)) B)-f i (insert (squeezeSite z) B))‖+
      ‖asepFiniteRangeTagMark ρ z (f i) B‖):=by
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
      · exact asepFiniteRangeTagMarkRowBound I ρ hρ hρ1 z f R hf B
    _≤(20*(B.card:ℝ)+6)*R:=by
      have hX:(X.card:ℝ)≤2*(B.card:ℝ):=by exact_mod_cast actualPalmBulkAffectedSitesCard B z
      nlinarith [mul_le_mul_of_nonneg_right hX (show 0≤10*R by positivity)]

#print axioms asepFiniteRangeDirectionGeneratorRowBound
end
end ASEPTwoPin
