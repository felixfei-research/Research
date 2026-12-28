import ASEPActualPalmBulkGeneratorRowFormula
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualCoefficientRowBound {ι:Type*} (I:Finset ι) (f:ι→Finset Site→ℂ) (R:ℝ):Prop:=
  ∀B,∑i∈I,‖f i B‖≤R

theorem actualVacancyDiagonalNormBound (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a:Site) (B:Finset Site):
    ‖actualVacancyDiagonal ρ a B‖≤1∧‖1-actualVacancyDiagonal ρ a B‖≤1:=by
  have h1:‖(ρ:ℂ)‖≤1:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hρ];exact hρ1
  have h2:‖(1:ℂ)-(ρ:ℂ)‖≤1:=by
    rw [show (1:ℂ)-(ρ:ℂ)=((1-ρ:ℝ):ℂ) by push_cast;rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hρ1)]
    linarith
  unfold actualVacancyDiagonal
  split_ifs
  · exact ⟨h1,h2⟩
  · rw [show (1:ℂ)-(1-(ρ:ℂ))=(ρ:ℂ) by ring]
    exact ⟨h2,h1⟩

theorem actualBernoulliScaleNormBound (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1):
    ‖(Real.sqrt (ρ*(1-ρ)):ℂ)‖≤1:=by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have h:ρ*(1-ρ)≤1:=by nlinarith [sq_nonneg ρ]
  simpa using Real.sqrt_le_sqrt h

theorem actualCoefficientRowBoundSum {ι:Type*} (I:Finset ι) (u v:ι→Finset Site→ℂ) (R S:ℝ)
    (hu:actualCoefficientRowBound I u R) (hv:actualCoefficientRowBound I v S):
    actualCoefficientRowBound I (fun i B=>u i B+v i B) (R+S):=by
  intro B
  calc
    _≤∑i∈I,(‖u i B‖+‖v i B‖):=Finset.sum_le_sum (fun i _=>norm_add_le _ _)
    _≤_:=by rw [Finset.sum_add_distrib];exact add_le_add (hu B) (hv B)

theorem actualCoefficientRowBoundSub {ι:Type*} (I:Finset ι) (u v:ι→Finset Site→ℂ) (R S:ℝ)
    (hu:actualCoefficientRowBound I u R) (hv:actualCoefficientRowBound I v S):
    actualCoefficientRowBound I (fun i B=>u i B-v i B) (R+S):=by
  apply actualCoefficientRowBoundSum I u (fun i B=>-v i B) R S hu
  intro B
  simpa using hv B

theorem actualCoefficientRowBoundScale {ι:Type*} (I:Finset ι) (u:ι→Finset Site→ℂ) (R:ℝ) (c:ℂ)
    (hu:actualCoefficientRowBound I u R):
    actualCoefficientRowBound I (fun i B=>c*u i B) (‖c‖*R):=by
  intro B
  simp_rw [norm_mul,←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hu B) (norm_nonneg c)

theorem actualCoefficientRowBoundVacancy {ι:Type*} (I:Finset ι) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a:Site)
    (f:ι→Finset Site→ℂ) (R:ℝ) (hf:actualCoefficientRowBound I f R):
    actualCoefficientRowBound I (fun i=>actualVacancyBlock ρ a (f i)) (2*R):=by
  intro B
  have hd:‖actualVacancyDiagonal ρ a B‖≤1:=(actualVacancyDiagonalNormBound ρ hρ hρ1 a B).1
  have hs:=actualBernoulliScaleNormBound ρ hρ hρ1
  simp_rw [actualVacancyBlockToggle]
  calc
    _≤∑i∈I,(‖actualVacancyDiagonal ρ a B‖*‖f i B‖+‖(Real.sqrt (ρ*(1-ρ)):ℂ)‖*‖f i (actualCloudToggle a B)‖):=by
      apply Finset.sum_le_sum;intro i _
      simpa only [norm_mul] using norm_sub_le (actualVacancyDiagonal ρ a B*f i B) ((Real.sqrt (ρ*(1-ρ)):ℂ)*f i (actualCloudToggle a B))
    _≤∑i∈I,(‖f i B‖+‖f i (actualCloudToggle a B)‖):=by
      apply Finset.sum_le_sum;intro i _
      exact add_le_add (by simpa using mul_le_mul_of_nonneg_right hd (norm_nonneg _)) (by simpa using mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    _≤2*R:=by rw [Finset.sum_add_distrib,two_mul];exact add_le_add (hf B) (hf _)

theorem actualCoefficientRowBoundOccupied {ι:Type*} (I:Finset ι) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a:Site)
    (f:ι→Finset Site→ℂ) (R:ℝ) (hf:actualCoefficientRowBound I f R):
    actualCoefficientRowBound I (fun i=>actualOccupiedBlock ρ a (f i)) (2*R):=by
  intro B
  have hd:‖1-actualVacancyDiagonal ρ a B‖≤1:=(actualVacancyDiagonalNormBound ρ hρ hρ1 a B).2
  have hs:=actualBernoulliScaleNormBound ρ hρ hρ1
  have he (i:ι):actualOccupiedBlock ρ a (f i) B=(1-actualVacancyDiagonal ρ a B)*f i B+(Real.sqrt (ρ*(1-ρ)):ℂ)*f i (actualCloudToggle a B):=by
    unfold actualOccupiedBlock;rw [actualVacancyBlockToggle];ring
  simp_rw [he]
  calc
    _≤∑i∈I,(‖1-actualVacancyDiagonal ρ a B‖*‖f i B‖+‖(Real.sqrt (ρ*(1-ρ)):ℂ)‖*‖f i (actualCloudToggle a B)‖):=by
      apply Finset.sum_le_sum;intro i _
      simpa only [norm_mul] using norm_add_le ((1-actualVacancyDiagonal ρ a B)*f i B) ((Real.sqrt (ρ*(1-ρ)):ℂ)*f i (actualCloudToggle a B))
    _≤∑i∈I,(‖f i B‖+‖f i (actualCloudToggle a B)‖):=by
      apply Finset.sum_le_sum;intro i _
      exact add_le_add (by simpa using mul_le_mul_of_nonneg_right hd (norm_nonneg _)) (by simpa using mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    _≤2*R:=by rw [Finset.sum_add_distrib,two_mul];exact add_le_add (hf B) (hf _)

theorem actualCoefficientRowBoundPermutation {ι:Type*} (I:Finset ι) (e:Site≃Site) (f:ι→Finset Site→ℂ) (R:ℝ)
    (hf:actualCoefficientRowBound I f R):actualCoefficientRowBound I (fun i=>actualCloudPermutation e (f i)) R:=by
  intro B
  exact hf _

theorem actualCoefficientRowBoundBulkMark {ι:Type*} (I:Finset ι) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a b:Site)
    (f:ι→Finset Site→ℂ) (R:ℝ) (hf:actualCoefficientRowBound I f R):
    actualCoefficientRowBound I (fun i=>actualBulkDirectedMarkOperator ρ a b (f i)) (8*R):=by
  unfold actualBulkDirectedMarkOperator actualBulkDirectedRateBlock
  have h:=actualCoefficientRowBoundSub I (fun i=>actualCloudPermutation (Equiv.swap a b) (f i)) f R R
    (actualCoefficientRowBoundPermutation I _ f R hf) hf
  have h' :=actualCoefficientRowBoundVacancy I ρ hρ hρ1 b _ _ h
  have h'' :=actualCoefficientRowBoundOccupied I ρ hρ hρ1 a _ _ h'
  convert h'' using 1 <;> ring

theorem actualCoefficientRowBoundTagMark {ι:Type*} (I:Finset ι) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (j:TaggedShiftKind)
    (f:ι→Finset Site→ℂ) (R:ℝ) (hf:actualCoefficientRowBound I f R):
    actualCoefficientRowBound I (fun i=>actualPalmTaggedMarkOperator ρ j (f i)) (4*R):=by
  have h:actualCoefficientRowBound I (fun i=>actualPalmTaggedDifference j (f i)) (R+R):=by
    intro B
    simp_rw [actualPalmTaggedDifferenceExact]
    exact actualCoefficientRowBoundSub I (fun i=>actualCloudPermutation (actualPalmSiteEquiv j) (f i)) f R R
      (actualCoefficientRowBoundPermutation I _ f R hf) hf B
  have h':=actualCoefficientRowBoundVacancy I ρ hρ hρ1 (squeezeSite (actualPalmDirection j)) _ _ h
  convert h' using 1 <;> ring

#print axioms actualCoefficientRowBoundVacancy
#print axioms actualCoefficientRowBoundBulkMark
#print axioms actualCoefficientRowBoundTagMark
end
end ASEPTwoPin
