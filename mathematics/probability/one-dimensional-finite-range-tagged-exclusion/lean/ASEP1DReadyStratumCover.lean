import ASEP1DReadyStratumGeometricTail
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem rightOccupiedTailZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    palmMeasure ρ hρ hρ1 {η|∀x≥0,η x=true}=0:=by
  apply le_antisymm _ bot_le
  have hl:Tendsto (fun n:ℕ=>ENNReal.ofReal (ρ^n)) atTop (𝓝 0):=by simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1)
  apply ge_of_tendsto hl
  apply Eventually.of_forall
  intro n
  have H:=finiteOccupiedMass ρ hρ hρ1 (rightBlock 0 n)
  rw [show (rightBlock 0 n).card=n by simp [rightBlock]] at H
  rw [←H]
  apply measure_mono
  intro η h x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  exact h _ (by change 0≤0+(i:ℤ);omega)
theorem leftOccupiedTailZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    palmMeasure ρ hρ hρ1 {η|∀x≤ -1,η x=true}=0:=by
  apply le_antisymm _ bot_le
  have hl:Tendsto (fun n:ℕ=>ENNReal.ofReal (ρ^n)) atTop (𝓝 0):=by simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1)
  apply ge_of_tendsto hl
  apply Eventually.of_forall
  intro n
  have H:=finiteOccupiedMass ρ hρ hρ1 (leftBlock (-1) n)
  rw [show (leftBlock (-1) n).card=n by simp [leftBlock]] at H
  rw [←H]
  apply measure_mono
  intro η h x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  exact h _ (by change -1-(i:ℤ)≤ -1;omega) -- replace orientation below
theorem ae_rightVacant (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    ∀ᵐη∂palmMeasure ρ hρ hρ1,∃x:ℤ,0≤x∧η x=false:=by
  rw [ae_iff]
  convert rightOccupiedTailZero ρ hρ hρ1 using 2
  ext η
  simp only [Set.mem_setOf_eq]
  push_neg
  constructor <;> intro H x hx
  · cases e:η x <;> simp_all
  · rw [H x hx];decide
theorem ae_leftVacant (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    ∀ᵐη∂palmMeasure ρ hρ hρ1,∃x:ℤ,x≤ -1∧η x=false:=by
  rw [ae_iff]
  convert leftOccupiedTailZero ρ hρ hρ1 using 2
  ext η
  simp only [Set.mem_setOf_eq]
  push_neg
  constructor <;> intro H x hx
  · cases e:η x <;> simp_all
  · rw [H x hx];decide
theorem vacancyFront_exists (η:ℤ→Bool) (h:∃x:ℤ,0≤x∧η x=false):
    ∃N:ℕ,vacancyFrontNat (2*N+1) η=N:=by
  have hn:hasNext (fun x=> !(η x)) 0:=by
    obtain ⟨x,hx,hv⟩:=h
    refine ⟨x.toNat,?_⟩
    rw [zero_add,Int.toNat_of_nonneg hx]
    change (!η x)=true;rw [hv];rfl
  let N:=nextGap (fun x=> !(η x)) 0
  refine ⟨N,?_⟩
  let R:=2*N+1
  change nextGap (orderClamp (R:ℤ) (fun x=> !(η x))) 0=N
  apply (nextGap_eq_iff _ 0 (hasNext_of_unbounded _ (orderClamp_twoSided _ _).1 0) N).mpr
  constructor
  · unfold orderClamp
    have H:|unsqueeze (0+(N:ℤ))|≤(R:ℤ):=by rw [zero_add,unsqueeze,if_pos (by positivity),abs_of_nonneg (by positivity)];unfold R;omega
    rw [if_pos H]
    exact nextGap_spec _ _ hn
  · intro k hk
    unfold orderClamp
    have H:|unsqueeze (0+(k:ℤ))|≤(R:ℤ):=by rw [zero_add,unsqueeze,if_pos (by positivity),abs_of_nonneg (by positivity)];unfold R;omega
    rw [if_pos H]
    exact nextGap_min _ _ hn k hk
theorem readyStrata_coverAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (Q:ℕ) (hQ:1≤Q) (dir:Bool):
    ∀ᵐη∂palmMeasure ρ hρ hρ1,η∈anchorReadySet Q∨(∃N≥Q,η∈largeGapStratum N)∨
      (∃N≥Q,η∈if dir then rightFrontStratum Q N (2*N+1) else leftFrontStratum Q N (2*N+1)):=by
  filter_upwards [(ae_rightOccupied ρ hρ hρ1).and (ae_leftOccupied ρ hρ hρ1),ae_rightVacant ρ hρ hρ1,ae_leftVacant ρ hρ hρ1] with η hη hR hL
  by_cases hG:Q≤gapSequence η 0
  · exact Or.inr (Or.inl ⟨_,hG,rfl⟩)
  · by_cases hS:solidNeighborhood Q η
    · have H:∃x:ℤ,0≤x∧reflectConfig η x=false:=by
        obtain ⟨x,hx,hv⟩:=hL
        refine ⟨-1-x,by omega,?_⟩
        change η (-1-(-1-x))=false
        convert hv using 1 <;> ring
      cases dir
      · obtain ⟨N,hN⟩:=vacancyFront_exists (reflectConfig η) H
        have hQR:Q≤2*N+1:=by
          by_contra! H
          have hV:=vacancyFrontNat_spec (2*N+1) (reflectConfig η) (by rw [hN];omega)
          have hs:solidNeighborhood Q (reflectConfig η):=(reflectConfig_solid Q η).mpr hS
          have h:=hs ((vacancyFrontNat (2*N+1) (reflectConfig η):ℤ)+1) (by rw [hN,abs_of_nonneg (by positivity)];omega)
          rw [hV] at h;contradiction
        have hQN:=vacancyFront_solidLower (2*N+1) Q hQR (reflectConfig η) ((reflectConfig_solid Q η).mpr hS)
        exact Or.inr (Or.inr ⟨N,hN ▸ hQN,⟨hS,hN⟩⟩)
      · obtain ⟨N,hN⟩:=vacancyFront_exists η hR
        have hQR:Q≤2*N+1:=by
          by_contra! H
          have hV:=vacancyFrontNat_spec (2*N+1) η (by rw [hN];omega)
          have h:=hS ((vacancyFrontNat (2*N+1) η:ℤ)+1) (by rw [hN,abs_of_nonneg (by positivity)];omega)
          rw [hV] at h;contradiction
        have hQN:=vacancyFront_solidLower (2*N+1) Q hQR η hS
        exact Or.inr (Or.inr ⟨N,hN ▸ hQN,⟨hS,hN⟩⟩)
    · exact Or.inl (anchorReady_of_notSolid Q η hη (lt_of_not_ge hG) hS)
#print axioms rightOccupiedTailZero
#print axioms leftOccupiedTailZero
#print axioms ae_rightVacant
#print axioms ae_leftVacant
#print axioms vacancyFront_exists
#print axioms readyStrata_coverAE
end
end ASEP1D
