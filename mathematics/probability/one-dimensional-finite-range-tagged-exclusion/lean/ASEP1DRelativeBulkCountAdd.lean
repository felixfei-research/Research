import ASEP1DRelativeBulkNaturalPast
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRelativeBulkCount_larger (S:Finset ℤ) (b w:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t T:NNReal)
    (ht:t≤T) (hf:(actualRelativeBulkJumpTimes S b w a t).Finite) (hF:(actualRelativeBulkJumpTimes S b w a T).Finite):
    actualRelativeBulkCount S b w a s t =
      ∑v∈hF.toFinset,if s<v∧v≤t then relativeBulkRecordTest S b w (localLeftValue (actualRelativeBulkRecord S b w a) v) (actualRelativeBulkRecord S b w a v) else 0:=by
  unfold actualRelativeBulkCount
  rw [dif_pos hf]
  apply Finset.sum_subset
  · intro v hv
    have H:=Set.Finite.mem_toFinset hf |>.mp hv
    exact Set.Finite.mem_toFinset hF |>.mpr ⟨H.1.trans ht,H.2⟩
  · intro v hv hn
    apply if_neg
    intro H
    have h:=Set.Finite.mem_toFinset hF |>.mp hv
    exact hn (Set.Finite.mem_toFinset hf |>.mpr ⟨H.2,h.2⟩)
theorem actualRelativeBulkCount_addAE (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (b w:ℤ):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀s t T:NNReal,s≤t→t≤T→
      actualRelativeBulkCount S b w a s t+actualRelativeBulkCount S b w a t T=actualRelativeBulkCount S b w a s T:=by
  filter_upwards [actualRelativeBulkJumpTimes_finiteAE S ρ hρ hρ1 p hp b w] with a hf
  intro s t T hs ht
  rw [actualRelativeBulkCount_larger S b w a s t T ht (hf t) (hf T)]
  unfold actualRelativeBulkCount
  rw [dif_pos (hf T),dif_pos (hf T),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases h:s<v∧v≤t
  · have h2:¬(t<v∧v≤T):=fun h2=>not_lt_of_ge h.2 h2.1
    simp [h,h2,show s<v∧v≤T from ⟨h.1,h.2.trans ht⟩]
  · by_cases h2:t<v∧v≤T
    · simp [h,h2,show s<v∧v≤T from ⟨hs.trans_lt h2.1,h2.2⟩]
    · have h3:¬(s<v∧v≤T):=by intro H;rcases le_or_gt v t with H'|H';exact h ⟨H.1,H'⟩;exact h2 ⟨H',H.2⟩
      simp [h,h2,h3]
theorem actualRelativeBulkCount_nonneg (S:Finset ℤ) (b w:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal):
    0≤actualRelativeBulkCount S b w a s t:=by
  unfold actualRelativeBulkCount
  split_ifs with h
  · apply Finset.sum_nonneg
    intro v hv
    unfold relativeBulkRecordTest
    split_ifs <;> norm_num
  · rfl
#print axioms actualRelativeBulkCount_larger
#print axioms actualRelativeBulkCount_addAE
#print axioms actualRelativeBulkCount_nonneg
end
end ASEP1D
