import ASEPFiniteRangeMatchedDrift
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def asepFiniteRangeSymmetricSupport (S:Finset Site):Finset Site:=S∪S.image Neg.neg∪asepFiniteRangeUnitSupport

theorem asepFiniteRangeSymmetricSupportNeg (S:Finset Site) (z:Site):
    -z∈asepFiniteRangeSymmetricSupport S↔z∈asepFiniteRangeSymmetricSupport S:=by
  have hu:z∈asepFiniteRangeUnitSupport↔ -z∈asepFiniteRangeUnitSupport:=by
    rw [asepUnitSupportExact]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (h|h|h|h) <;> subst z <;> decide
    · rintro (h|h|h|h)
      all_goals have H:=congrArg Neg.neg h;rw [neg_neg] at H;simp [H]
  unfold asepFiniteRangeSymmetricSupport
  simp only [Finset.mem_union,Finset.mem_image]
  constructor
  · rintro ((h|⟨x,hx,he⟩)|h)
    · exact Or.inl (Or.inr ⟨-z,h,neg_neg _⟩)
    · have he':x=z:=neg_injective he
      exact Or.inl (Or.inl (he' ▸ hx))
    · exact Or.inr (hu.mpr h)
  · rintro ((h|⟨x,hx,he⟩)|h)
    · exact Or.inl (Or.inr ⟨z,h,rfl⟩)
    · have he':x= -z:=by rw [←he,neg_neg]
      exact Or.inl (Or.inl (he' ▸ hx))
    · exact Or.inr (hu.mp h)

def asepFiniteRangeCushion (S:Finset Site) (q:Site→ℝ) (z:Site):ℝ:=
  if z∈S then max |q z| |q (-z)|+1 else 0

theorem asepFiniteRangeCushionSymmetric (S:Finset Site) (hS:∀z,-z∈S↔z∈S) (q:Site→ℝ) (z:Site):
    asepFiniteRangeCushion S q (-z)=asepFiniteRangeCushion S q z:=by
  unfold asepFiniteRangeCushion
  simp [hS z,max_comm]

theorem asepFiniteRangeCushionPositive (S:Finset Site) (q:Site→ℝ) (z:Site) (hz:z∈S):
    1≤asepFiniteRangeCushion S q z∧1≤q z+asepFiniteRangeCushion S q z:=by
  unfold asepFiniteRangeCushion
  rw [if_pos hz]
  have H:=le_max_left |q z| |q (-z)|
  constructor <;> linarith [abs_nonneg (q z),neg_abs_le (q z)]

theorem asepFiniteRangeRateMeanSymmetricZero (S:Finset Site) (hS:∀z,-z∈S↔z∈S)
    (r:Site→ℝ) (hr:∀z,r (-z)=r z) (k:Fin 2):
    asepFiniteRangeRateMean S r k=0:=by
  let f:=fun z:Site=>r z*(actualPalmSiteAxis k z:ℝ)
  have h:∑z∈S,f z=∑z∈S,f (-z):=by
    apply Finset.sum_bij (fun z _=> -z)
    · intro z hz;exact (hS z).2 hz
    · intro z hz w hw he;exact neg_injective he
    · intro z hz;exact ⟨-z,(hS z).2 hz,neg_neg _⟩
    · intro z hz;simp
  have hneg:∀z,f (-z)= -f z:=by
    intro z;unfold f;rw [hr]
    unfold actualPalmSiteAxis
    split_ifs <;> simp
  simp_rw [hneg,Finset.sum_neg_distrib] at h
  unfold asepFiniteRangeRateMean
  change ∑z∈S,f z=0
  linarith

theorem asepFiniteRangeMeanZeroSplit (S:Finset Site) (hS:∀z,-z∈S↔z∈S)
    (q:Site→ℝ) (hq:∀k,asepFiniteRangeRateMean S q k=0):
    let r:=asepFiniteRangeCushion S q
    (∀z,r (-z)=r z)∧(∀z∈S,1≤r z∧1≤q z+r z)∧
    (∀k,asepFiniteRangeRateMean S r k=0∧asepFiniteRangeRateMean S (fun z=>q z+r z) k=0):=by
  intro r
  have hr:=asepFiniteRangeCushionSymmetric S hS q
  refine ⟨hr,asepFiniteRangeCushionPositive S q,?_⟩
  intro k
  have h0:=asepFiniteRangeRateMeanSymmetricZero S hS r hr k
  refine ⟨h0,?_⟩
  unfold asepFiniteRangeRateMean
  simp_rw [add_mul,Finset.sum_add_distrib]
  change asepFiniteRangeRateMean S q k+asepFiniteRangeRateMean S r k=0
  rw [hq k,h0,add_zero]
#print axioms asepFiniteRangeSymmetricSupport
#print axioms asepFiniteRangeSymmetricSupportNeg
#print axioms asepFiniteRangeCushion
#print axioms asepFiniteRangeCushionSymmetric
#print axioms asepFiniteRangeCushionPositive
#print axioms asepFiniteRangeRateMeanSymmetricZero
#print axioms asepFiniteRangeMeanZeroSplit
end
end ASEPTwoPin
