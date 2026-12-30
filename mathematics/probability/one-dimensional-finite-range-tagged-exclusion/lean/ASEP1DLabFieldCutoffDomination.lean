import ASEP1DLabFieldRate
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labFieldWeightedCountCutoff_nonneg_monoAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (D:Finset ℤ) (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀s t:NNReal,
      (∀K,0≤labFieldWeightedCountCutoff S (fun u z=>|q u z|) a s t K)∧
      Monotone (labFieldWeightedCountCutoff S (fun u z=>|q u z|) a s t)∧
      ∀K,|labFieldWeightedCountCutoff S q a s t K|≤labFieldWeightedCountCutoff S (fun u z=>|q u z|) a s t K:=by
  let qA:=fun u z=>|q u z|
  have hqa:∀u∉D,∀z,qA u z=0:=by intro u hu z;unfold qA;rw [hq u hu,abs_zero]
  filter_upwards [labFieldWeightedCountCutoff_interchangeAE S hS ρ hρ hρ1 p hp D q hq,labFieldWeightedCountCutoff_interchangeAE S hS ρ hρ hρ1 p hp D qA hqa,labFieldJumpTimes_finiteAE S hS ρ hρ hρ1 p hp] with a ha haA hf
  intro s t
  have hN:∀b i v,0≤labPhysicalFieldJumpWeight S b i qA a v:=by intros;unfold labPhysicalFieldJumpWeight qA;split_ifs;exact abs_nonneg _;rfl
  refine ⟨?_,?_,?_⟩
  · intro K
    rw [haA s t (hf D t) K]
    apply Finset.sum_nonneg;intro v hv;split_ifs
    · exact Finset.sum_nonneg fun i hi=>Finset.sum_nonneg fun b hb=>hN b i v
    · rfl
  · intro K K' hKK
    rw [haA s t (hf D t) K,haA s t (hf D t) K']
    apply Finset.sum_le_sum;intro v hv;split_ifs
    · apply Finset.sum_le_sum;intro i hi
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro b hb;rw [Finset.mem_Icc] at hb ⊢;omega
      · intro b hb hnot;exact hN b i v
    · rfl
  · intro K
    rw [ha s t (hf D t) K,haA s t (hf D t) K]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro v hv
    split_ifs
    · apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum;intro i hi
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum;intro b hb
      unfold labPhysicalFieldJumpWeight qA
      split_ifs <;> simp
    · simp
theorem labFieldRateCutoff_jointMeasurable (S:Finset ℤ) (p:ℤ→ℝ) (q:ℤ→ℤ→ℝ) (K:ℕ):
    Measurable (Function.uncurry (fun a t=>labFieldRateCutoff S p q a t K)):=by
  unfold labFieldRateCutoff Function.uncurry
  apply Finset.measurable_sum
  intro i hi
  apply Finset.measurable_sum
  intro b hb
  exact (labFieldWeight_joint S q b i.val.1).mul (relativeArrowRateAt_jointMeasurable S p b i)
theorem labFieldRate_measurable (S D:Finset ℤ) (p:ℤ→ℝ) (q:ℤ→ℤ→ℝ):
    Measurable (labFieldRate S D p q):=by
  unfold labFieldRate
  apply Finset.measurable_sum
  intro i hi
  apply Finset.measurable_sum
  intro u hu
  apply measurable_const.mul
  unfold labArrowGateReal
  exact (labOccReal_measurable u).mul (measurable_const.sub (labOccReal_measurable (u+i.val.1)))
#print axioms labFieldWeightedCountCutoff_nonneg_monoAE
#print axioms labFieldRateCutoff_jointMeasurable
#print axioms labFieldRate_measurable
end
end ASEP1D
