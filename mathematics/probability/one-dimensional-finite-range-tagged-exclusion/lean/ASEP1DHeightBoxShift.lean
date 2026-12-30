import ASEP1DHeightBoxVariation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
def heightShiftEmbedding (z:ℤ):ℤ↪ℤ where
  toFun k:=k+z
  inj' := by intro a b h;change a+z=b+z at h;omega
theorem heightBoxWeight_shiftVariationNat (N:ℕ) (hN:0<N) (y:ℝ) (V:Finset ℤ) (z:ℕ):
    ∑ k∈V,|heightBoxWeight N y k-heightBoxWeight N y (k+(z:ℤ))|≤2*z/(N:ℝ) := by
  induction z with
  | zero => simp
  | succ z ih =>
    have h:=heightBoxWeight_adjacentVariation N hN y (V.map (heightShiftEmbedding (z:ℤ)))
    rw [Finset.sum_map] at h
    change ∑k∈V,|heightBoxWeight N y (k+(z:ℤ))-heightBoxWeight N y (k+(z:ℤ)+1)|≤2/(N:ℝ) at h
    calc
      _ ≤ ∑k∈V,(|heightBoxWeight N y k-heightBoxWeight N y (k+(z:ℤ))|+
          |heightBoxWeight N y (k+(z:ℤ))-heightBoxWeight N y (k+(z:ℤ)+1)|):=by
        apply Finset.sum_le_sum
        intro k hk
        push_cast
        rw [←add_assoc]
        exact abs_sub_le _ _ _
      _ ≤ _:=by
        rw [Finset.sum_add_distrib,Nat.cast_succ]
        have H:=add_le_add ih h
        convert H using 1 <;> ring
theorem heightBoxWeight_shiftVariation (N:ℕ) (hN:0<N) (y:ℝ) (V:Finset ℤ) (z:ℤ):
    ∑ k∈V,|heightBoxWeight N y k-heightBoxWeight N y (k+z)|≤2*z.natAbs/(N:ℝ) := by
  cases z with
  | ofNat z => simpa using heightBoxWeight_shiftVariationNat N hN y V z
  | negSucc z =>
    have h:=heightBoxWeight_shiftVariationNat N hN y (V.map (heightShiftEmbedding (Int.negSucc z))) (z+1)
    rw [Finset.sum_map] at h
    change ∑ k∈V,|heightBoxWeight N y (k+Int.negSucc z)-
      heightBoxWeight N y (k+Int.negSucc z+((z+1:ℕ):ℤ))|≤2*((z+1:ℕ):ℝ)/N at h
    have he:∀ k:ℤ,k+Int.negSucc z+((z+1:ℕ):ℤ)=k:=by intro k;omega
    simp_rw [he,abs_sub_comm (heightBoxWeight N y (_+Int.negSucc z))] at h
    simpa using h
#print axioms heightBoxWeight_shiftVariationNat
#print axioms heightBoxWeight_shiftVariation
end
end ASEP1D
