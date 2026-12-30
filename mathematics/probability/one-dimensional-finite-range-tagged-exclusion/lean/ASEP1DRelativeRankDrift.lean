import ASEP1DOrdinaryRankOvertake
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
def relTagRankIncrement (η:ℤ→Bool) (z:ℤ):ℤ:=
  if 0<z then strictBetweenCount (palmOccupation η) 0 z else -strictBetweenCount (palmOccupation η) 0 z
def relBulkRankIncrement (a z:ℤ):ℤ:=-jumpCurrent 0 a (a+z)
def rankBulkSites (z:ℤ):Finset ℤ:=Finset.Icc (-|z|) |z|
theorem strictBetweenCount_translate (X a b:ℤ) (ζ:ℤ→Bool):
    strictBetweenCount (fun x=>ζ (x-X)) (X+a) (X+b)=strictBetweenCount ζ a b:=by
  unfold strictBetweenCount
  apply Finset.sum_bij (fun x _=>x-X)
  · intro x hx
    simp only [Finset.mem_Ioo] at *
    omega
  · intro x hx y hy he;omega
  · intro x hx
    refine ⟨X+x,?_ ,by omega⟩
    simp only [Finset.mem_Ioo] at *
    omega
  · intro x hx;rfl
theorem jumpCurrent_translate (X c a b:ℤ):jumpCurrent (X+c) (X+a) (X+b)=jumpCurrent c a b:=by
  unfold jumpCurrent leftIndicator
  have h1:X+a≤X+c↔a≤c:=by omega
  have h2:X+b≤X+c↔b≤c:=by omega
  simp [h1,h2]
theorem rankTag_relative (X z:ℤ) (η:ℤ→Bool):
    ordinaryRankIncrement (labOccupation X η) X X z=relTagRankIncrement η z:=by
  unfold ordinaryRankIncrement relTagRankIncrement labOccupation
  rw [if_pos rfl]
  have he:strictBetweenCount (fun x=>palmOccupation η (x-X)) X (X+z)=strictBetweenCount (palmOccupation η) 0 z:=by
    simpa using strictBetweenCount_translate X 0 z (palmOccupation η)
  rw [he]
theorem rankBulk_relative (X a z:ℤ) (ha:a≠0) (η:ℤ→Bool):
    ordinaryRankIncrement (labOccupation X η) X (X+a) z=relBulkRankIncrement a z:=by
  unfold ordinaryRankIncrement relBulkRankIncrement
  rw [if_neg (by omega)]
  simpa [zero_add,add_assoc] using congrArg Neg.neg (jumpCurrent_translate X 0 a (a+z))
theorem rankBulk_outside_zero (a z:ℤ) (h:a∉rankBulkSites z):relBulkRankIncrement a z=0:=by
  by_contra! hn
  unfold relBulkRankIncrement at hn
  have hn':jumpCurrent 0 a (a+z)≠0:=fun h=>hn (by rw [h,neg_zero])
  rw [jumpCurrent_crossing_sign] at hn'
  unfold rankBulkSites at h
  rw [Finset.mem_Icc] at h
  apply h
  split_ifs at hn' with h1 h2
  · have hz:0≤z:=by omega
    rw [abs_of_nonneg hz];omega
  · have hz:z≤0:=by omega
    rw [abs_of_nonpos hz];omega
  · contradiction
def rankTagDrift (S:Finset ℤ) (p:ℤ→ℝ) (η:ℤ→Bool):ℝ:=
  ∑z∈S,p z*(if η (squeeze z)=false then (relTagRankIncrement η z:ℝ) else 0)
def rankBulkDrift (S:Finset ℤ) (p:ℤ→ℝ) (η:ℤ→Bool):ℝ:=
  ∑z∈S,p z*(∑a∈rankBulkSites z,if bulkGate z a η then (relBulkRankIncrement a z:ℝ) else 0)
def rankDrift (S:Finset ℤ) (p:ℤ→ℝ) (η:ℤ→Bool):ℝ:=rankTagDrift S p η+rankBulkDrift S p η
#print axioms strictBetweenCount_translate
#print axioms jumpCurrent_translate
#print axioms rankTag_relative
#print axioms rankBulk_relative
#print axioms rankBulk_outside_zero
end
end ASEP1D
