import ASEP1DHeightBoxArrow
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
theorem heightArrow_shiftMass (N:ℕ) (hN:0<N) (y:ℝ) (D:Finset ℤ) (a:ℤ):
    ∑u∈D,heightBoxWeight N y (u+a)≤1 := by
  have h:=heightBoxWeight_partialMass N hN y (D.map (heightShiftEmbedding a))
  rw [Finset.sum_map] at h
  exact h
theorem heightArrow_boxAbsMass (N:ℕ) (hN:0<N) (y:ℝ) (V D:Finset ℤ)
    (hV:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆V) (z:ℤ):
    ∑u∈D,|labCutArrowCoefficient V (heightBoxWeight N y) u z|≤z.natAbs := by
  have hw:∀k∉V,heightBoxWeight N y k=0:=fun k hk=>heightBoxWeight_support N y k (fun hh=>hk (hV hh))
  have H(a:ℤ):∑u∈D,|∑j∈Finset.range z.natAbs,heightBoxWeight N y (u+a+(j:ℤ))|≤z.natAbs:=by
    have eq(u:ℤ):|∑j∈Finset.range z.natAbs,heightBoxWeight N y (u+a+(j:ℤ))|=∑j∈Finset.range z.natAbs,heightBoxWeight N y (u+a+(j:ℤ)):=abs_of_nonneg (Finset.sum_nonneg fun j _=>heightBoxWeight_nonneg N y _)
    simp_rw [eq]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _j∈Finset.range z.natAbs,(1:ℝ):=by
        apply Finset.sum_le_sum
        intro j hj
        simp_rw [add_assoc]
        exact heightArrow_shiftMass N hN y D (a+(j:ℤ))
      _ = _:=by simp
  by_cases hz:0≤z
  · simp_rw [heightArrow_posRange _ _ hw _ z hz]
    simpa using H 0
  · simp_rw [heightArrow_negRange _ _ hw _ z (by omega),abs_neg]
    exact H z
theorem heightArrow_boxSquareMass (N:ℕ) (hN:0<N) (y:ℝ) (V D:Finset ℤ)
    (hV:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆V) (z:ℤ):
    ∑u∈D,(labCutArrowCoefficient V (heightBoxWeight N y) u z)^2≤(z.natAbs:ℝ)^2/N := by
  calc
    _ ≤ ∑u∈D,|labCutArrowCoefficient V (heightBoxWeight N y) u z| * ((z.natAbs:ℝ)/N):=by
      apply Finset.sum_le_sum
      intro u hu
      rw [←sq_abs,pow_two]
      exact mul_le_mul_of_nonneg_left (heightArrow_boxPointBound N y V hV u z) (abs_nonneg _)
    _ ≤ (z.natAbs:ℝ)*((z.natAbs:ℝ)/N):=by
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (heightArrow_boxAbsMass N hN y V D hV z) (by positivity)
    _ = _:=by ring
theorem heightArrow_boxFieldEnergy (N:ℕ) (hN:0<N) (y:ℝ) (S V D:Finset ℤ)
    (hV:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆V) (p:ℤ→ℝ) (hp:∀ z,0≤p z):
    labFieldSquareRateBound S D p (labCurrentField S V (heightBoxWeight N y))≤
      (∑i:{z:Site//z∈embeddedSupport S},p i.val.1*(i.val.1.natAbs:ℝ)^2)/(N:ℝ) := by
  unfold labFieldSquareRateBound
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  rw [←Finset.mul_sum, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (hp _)
  by_cases hz:i.val.1∈S
  · simp only [labCurrentField,if_pos hz]
    exact heightArrow_boxSquareMass N hN y V D hV _
  · simp [labCurrentField,hz]
    positivity
#print axioms heightArrow_boxAbsMass
#print axioms heightArrow_boxSquareMass
#print axioms heightArrow_boxFieldEnergy
end
end ASEP1D
