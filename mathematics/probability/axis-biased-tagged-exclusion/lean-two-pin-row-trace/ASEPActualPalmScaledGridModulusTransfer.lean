import ASEPActualPalmTaggedResidualSymmetricPathApproximation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section

def actualPalmScaledGridModulusEvent {Ω:Type*} (X:NNReal→Ω→ℝ) (T:NNReal) (m:ℕ) (ε:ℝ):Set Ω:=
  {a|∃j:Fin m,∃t:NNReal,t≤T/(m:NNReal)∧ε*Real.sqrt (T:ℝ)<
    |X ((j.val:NNReal)*(T/(m:NNReal))+t) a-X ((j.val:NNReal)*(T/(m:NNReal))) a|}

def actualPalmScaledPathDifferenceEvent {Ω:Type*} (X Y:NNReal→Ω→ℝ) (T:NNReal) (ε:ℝ):Set Ω:=
  {a|∃t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ)< |X t a-Y t a|}

theorem actualPalmScaledGridPointLE (T:NNReal) (m:ℕ) (j:Fin m) (t:NNReal) (ht:t≤T/(m:NNReal)):
    (j.val:NNReal)*(T/(m:NNReal))+t≤T:=by
  have hm:0<(m:NNReal):=by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  calc
    _≤(j.val:NNReal)*(T/(m:NNReal))+(T/(m:NNReal)):=add_le_add_left ht _
    _=((j.val:NNReal)+1)*(T/(m:NNReal)):=by ring
    _≤(m:NNReal)*(T/(m:NNReal)):=mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt) (zero_le _)
    _=T:=by rw [mul_comm,div_mul_cancel₀ _ hm.ne']

theorem actualPalmScaledGridModulusTransfer {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (X Y:NNReal→Ω→ℝ) (T:NNReal) (m:ℕ) (ε:ℝ):
    μ (actualPalmScaledGridModulusEvent X T m ε)≤
      μ (actualPalmScaledGridModulusEvent Y T m (ε/2))+
        μ (actualPalmScaledPathDifferenceEvent X Y T (ε/4)):=by
  apply le_trans (b:=μ (actualPalmScaledGridModulusEvent Y T m (ε/2)∪actualPalmScaledPathDifferenceEvent X Y T (ε/4))) _ (measure_union_le _ _)
  apply measure_mono
  intro a hA
  obtain ⟨j,t,ht,hbad⟩:=hA
  let r:NNReal:=(j.val:NNReal)*(T/(m:NNReal))
  have hrt:r+t≤T:=actualPalmScaledGridPointLE T m j t ht
  have hr:r≤T:=(le_add_of_nonneg_right (zero_le t)).trans hrt
  by_contra hno
  have h1:|Y (r+t) a-Y r a|≤ε/2*Real.sqrt (T:ℝ):=
    le_of_not_gt (fun h=>hno (Or.inl ⟨j,t,ht,h⟩))
  have h2:|X (r+t) a-Y (r+t) a|≤ε/4*Real.sqrt (T:ℝ):=
    le_of_not_gt (fun h=>hno (Or.inr ⟨r+t,hrt,h⟩))
  have h3:|X r a-Y r a|≤ε/4*Real.sqrt (T:ℝ):=
    le_of_not_gt (fun h=>hno (Or.inr ⟨r,hr,h⟩))
  change ε*Real.sqrt (T:ℝ)< |X (r+t) a-X r a| at hbad
  have he:X (r+t) a-X r a=(X (r+t) a-Y (r+t) a)+(Y (r+t) a-Y r a)-(X r a-Y r a):=by ring
  rw [he] at hbad
  have H:=abs_sub_le ((X (r+t) a-Y (r+t) a)+(Y (r+t) a-Y r a)) 0 (X r a-Y r a)
  simp only [sub_zero,zero_sub,abs_neg] at H
  linarith [abs_add_le (X (r+t) a-Y (r+t) a) (Y (r+t) a-Y r a)]

#print axioms actualPalmScaledGridModulusEvent
#print axioms actualPalmScaledPathDifferenceEvent
#print axioms actualPalmScaledGridPointLE
#print axioms actualPalmScaledGridModulusTransfer
end
end ASEPTwoPin
