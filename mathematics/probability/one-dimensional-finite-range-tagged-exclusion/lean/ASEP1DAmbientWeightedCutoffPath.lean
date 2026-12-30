import ASEP1DAmbientRateCutoff
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def ambientJumpTotal (S:Finset ℤ) (F:(ℤ→Bool)→ℝ) (φ:ℝ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal):ℝ:=
  if h:(actualAmbientCylinderJumpTimes S F a t).Finite then
    ∑v∈h.toFinset,if s<v∧v≤t then φ (actualAmbientCylinder S F a v-ambientCylinderBefore S F a v) else 0 else 0
theorem ambientWeightedCountCutoff_interchangeAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀s t:NNReal,∀hf:(actualAmbientCylinderJumpTimes S F a t).Finite,
      ∀φ:ℝ→ℝ,φ 0=0→∀K:ℕ,
      ambientWeightedCountCutoff S F φ a s t K=
      ∑v∈hf.toFinset,if s<v∧v≤t then ∑i:{z:Site//z∈embeddedSupport S},∑b∈Finset.Icc (-(K:ℤ)) (K:ℤ),ambientJumpWeight S b i F φ a v else 0:=by
  filter_upwards [actualRelativeArrowWeightedCount_jumpSumAE S hS ρ hρ hρ1 p hp R L hR hL hZ F hF] with a ha
  intro s t hf φ hφ K
  unfold ambientWeightedCountCutoff
  simp_rw [ha _ _ s t hf φ hφ]
  calc
    _=∑i:{z:Site//z∈embeddedSupport S},∑v∈hf.toFinset,∑b∈Finset.Icc (-(K:ℤ)) (K:ℤ),if s<v∧v≤t then ambientJumpWeight S b i F φ a v else 0:=by
      apply Finset.sum_congr rfl;intro i hi;rw [Finset.sum_comm]
    _=∑v∈hf.toFinset,∑i:{z:Site//z∈embeddedSupport S},∑b∈Finset.Icc (-(K:ℤ)) (K:ℤ),if s<v∧v≤t then ambientJumpWeight S b i F φ a v else 0:=by rw [Finset.sum_comm]
    _=_:=by
      apply Finset.sum_congr rfl;intro v hv;split_ifs with h
      · simp [h]
      · simp [h]
theorem ambientWeightedCountCutoff_eventuallyAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀s t:NNReal,∀φ:ℝ→ℝ,φ 0=0→
      ∀ᶠ K:ℕ in atTop,ambientWeightedCountCutoff S F φ a s t K=ambientJumpTotal S F φ a s t:=by
  filter_upwards [ambientWeightedCountCutoff_interchangeAE S hS ρ hρ hρ1 p hp R L hR hL hZ F hF,actualAmbientCylinderJumpTimes_finiteAE S hS ρ hρ hρ1 p hp R F hF,actualAmbientCylinderJump_legalAE S hS ρ hρ hρ1 p hp R F hF] with a ha hf hl
  intro s t φ hφ
  have H:∀v∈(hf t).toFinset,∀ᶠK:ℕ in atTop,
      (if s<v∧v≤t then ∑i:{z:Site//z∈embeddedSupport S},∑b∈Finset.Icc (-(K:ℤ)) (K:ℤ),ambientJumpWeight S b i F φ a v else 0)=
      (if s<v∧v≤t then φ (actualAmbientCylinder S F a v-ambientCylinderBefore S F a v) else 0):=by
    intro v hv
    by_cases h:s<v∧v≤t
    · obtain ⟨u,z,hz⟩:=hl v (pos_of_gt h.1) ((Set.Finite.mem_toFinset (hf t)).mp hv).2
      filter_upwards [eventually_ge_atTop (Int.natAbs (u-tagLeft S a v))] with K hK
      have hh:|u-tagLeft S a v|≤(K:ℤ):=by rw [←Int.natCast_natAbs];exact_mod_cast hK
      rw [if_pos h,if_pos h,ambientJumpWeight_sum_legal S F φ a v K u z hz,if_pos hh]
    · exact Eventually.of_forall fun K=>by simp [h]
  have H':∀ᶠK:ℕ in atTop,∀v∈(hf t).toFinset,
      (if s<v∧v≤t then ∑i:{z:Site//z∈embeddedSupport S},∑b∈Finset.Icc (-(K:ℤ)) (K:ℤ),ambientJumpWeight S b i F φ a v else 0)=
      (if s<v∧v≤t then φ (actualAmbientCylinder S F a v-ambientCylinderBefore S F a v) else 0):=(Finset.eventually_all _).mpr H
  filter_upwards [H'] with K hK
  rw [ha s t (hf t) φ hφ K,ambientJumpTotal,dif_pos (hf t)]
  exact Finset.sum_congr rfl hK
theorem ambientWeightedCountCutoff_nonneg_monoAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀s t:NNReal,
      (∀K,0≤ambientWeightedCountCutoff S F abs a s t K)∧
      Monotone (ambientWeightedCountCutoff S F abs a s t)∧
      ∀K,|ambientWeightedCountCutoff S F id a s t K|≤ambientWeightedCountCutoff S F abs a s t K:=by
  filter_upwards [ambientWeightedCountCutoff_interchangeAE S hS ρ hρ hρ1 p hp R L hR hL hZ F hF,actualAmbientCylinderJumpTimes_finiteAE S hS ρ hρ hρ1 p hp R F hF] with a ha hf
  intro s t
  have hN:∀b i v,0≤ambientJumpWeight S b i F abs a v:=by intros;unfold ambientJumpWeight;split_ifs;exact abs_nonneg _;rfl
  refine ⟨?_,?_,?_⟩
  · intro K
    rw [ha s t (hf t) abs abs_zero K]
    apply Finset.sum_nonneg;intro v hv;split_ifs
    · exact Finset.sum_nonneg fun i hi=>Finset.sum_nonneg fun b hb=>hN b i v
    · rfl
  · intro K K' hKK
    rw [ha s t (hf t) abs abs_zero K,ha s t (hf t) abs abs_zero K']
    apply Finset.sum_le_sum;intro v hv;split_ifs
    · apply Finset.sum_le_sum;intro i hi
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro b hb;rw [Finset.mem_Icc] at hb ⊢;omega
      · intro b hb hnot;exact hN b i v
    · rfl
  · intro K
    rw [ha s t (hf t) id rfl K,ha s t (hf t) abs abs_zero K]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum;intro v hv;split_ifs
    · apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum;intro i hi
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum;intro b hb
      unfold ambientJumpWeight
      split_ifs <;> simp
    · simp
#print axioms ambientWeightedCountCutoff_interchangeAE
#print axioms ambientWeightedCountCutoff_eventuallyAE
#print axioms ambientWeightedCountCutoff_nonneg_monoAE
end
end ASEP1D
