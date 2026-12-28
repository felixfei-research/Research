import ASEPActualVacancyCenteredLowBounds
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualLowDegreeOutput (n:ℕ) (r:ℝ) (f:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2):Finset Site→ℂ:=
  if hn:0<n then actualPhysicalBallProjection n hn r f hf else 0

theorem actualLowDegreeOutput_l2 (n:ℕ) (r:ℝ) (f:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2):
    Summable fun B=>‖actualLowDegreeOutput n r f hf B‖^2:=by
  unfold actualLowDegreeOutput
  split_ifs with h
  · exact actualPhysicalBallL2 _ _ _ _ _
  · simpa using (summable_zero:Summable (0:Finset Site→ℝ))

def actualLowTaggedDegree (r:ℕ→ℝ) (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ)
    (hu:∀n,Summable fun B=>‖u n B‖^2) (m:ℕ):Finset Site→ℂ:=
  actualLowDegreeOutput m (r m) (actualTaggedDifference j (u m)) (actualTaggedDifference_l2 j _ (hu m))

theorem actualLowTaggedDegree_l2 (r:ℕ→ℝ) (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ)
    (hu:∀n,Summable fun B=>‖u n B‖^2) (m:ℕ):
    Summable fun B=>‖actualLowTaggedDegree r j u hu m B‖^2:=
  actualLowDegreeOutput_l2 _ _ _ _

theorem actualHighTaggedDegree_sub (r:ℕ→ℝ) (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ)
    (hu:∀n,Summable fun B=>‖u n B‖^2) (hcard:∀n B,B.card≠n→u n B=0) (m:ℕ):
    actualHighTaggedOutput r j u hu m=(fun B=>actualTaggedDifference j (u m) B-actualLowTaggedDegree r j u hu m B):=by
  funext B
  unfold actualHighTaggedOutput actualLowTaggedDegree actualHighDegreeOutput actualLowDegreeOutput
  split_ifs with h
  · rfl
  · have he:m=0:=by omega
    subst m
    simp [actualTaggedDifference_zero j (u 0) (hcard 0) B]

theorem actualPinCreation_sub (a:Site) (f g:Finset Site→ℂ):
    actualPinCreation a (fun B=>f B-g B)=(fun B=>actualPinCreation a f B-actualPinCreation a g B):=by
  funext B;by_cases h:a∈B <;> simp [actualPinCreation,h]

theorem actualPinSlice_sub (a:Site) (f g:Finset Site→ℂ):
    pinSlice a (fun B=>f B-g B)=(fun B=>pinSlice a f B-pinSlice a g B):=by
  funext B;by_cases h:a∈B <;> simp [pinSlice,h]

theorem actualDegreeLowMass_sub (n:ℕ) (hn:0<n) (r:ℝ) (f g:Finset Site→ℂ)
    (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2):
    actualDegreeLowMass n hn r (fun B=>f B-g B) (actualL2_sub f g hf hg)≤
      2*(actualDegreeLowMass n hn r f hf+actualDegreeLowMass n hn r g hg):=by
  unfold actualDegreeLowMass
  rw [actualPhysicalBallProjection_sub]
  exact homogeneousSqMass_sub n _ _

theorem actualDegreeLowMass_eq (n:ℕ) (hn:0<n) (r:ℝ) (f g:Finset Site→ℂ)
    (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2) (h:f=g):
    actualDegreeLowMass n hn r f hf=actualDegreeLowMass n hn r g hg:=by subst g;rfl

#print axioms actualHighTaggedDegree_sub
#print axioms actualPinCreation_sub
#print axioms actualPinSlice_sub
#print axioms actualDegreeLowMass_sub
end
end ASEPTwoPin
