import LondonActualGroupSpatialGate
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {S:Type*} [Fintype S] [LinearOrder S]

abbrev LondonOrderedPair (S:Type*) [LinearOrder S]:= {p:S×S // p.1 < p.2}
def londonPairFirst (p:LondonOrderedPair S):S:=p.1.1
def londonPairSecond (p:LondonOrderedPair S):S:=p.1.2

lemma london_pair_index_ne (p:LondonOrderedPair S):londonPairFirst p≠londonPairSecond p:=ne_of_lt p.2

lemma london_pair_index_unique (p q:LondonOrderedPair S)(hn:p≠q):
    ({londonPairFirst p,londonPairSecond p}:Finset S)≠{londonPairFirst q,londonPairSecond q}:=by
  intro H
  have hPa:londonPairFirst p<londonPairSecond p:=p.2
  have hQa:londonPairFirst q<londonPairSecond q:=q.2
  have H1:londonPairFirst p=londonPairFirst q∨londonPairFirst p=londonPairSecond q:=by
    have J:londonPairFirst p∈({londonPairFirst q,londonPairSecond q}:Finset S):=by rw [←H];simp
    simpa using J
  have H2:londonPairSecond p=londonPairFirst q∨londonPairSecond p=londonPairSecond q:=by
    have J:londonPairSecond p∈({londonPairFirst q,londonPairSecond q}:Finset S):=by rw [←H];simp
    simpa using J
  rcases H1 with h1|h1 <;> rcases H2 with h2|h2
  · exact (ne_of_lt hPa) (h1.trans h2.symm)
  · apply hn;apply Subtype.ext;exact Prod.ext h1 h2
  · rw [h1,h2] at hPa;exact (not_lt_of_ge hQa.le) hPa
  · exact (ne_of_lt hPa) (h1.trans h2.symm)

lemma london_ordered_pair_sum (f:S→S→ℝ)(hS:∀i j,f i j=f j i):
    (1/2:ℝ)*(∑i:S,∑j∈Finset.univ.erase i,f i j)=
      ∑p:LondonOrderedPair S,f (londonPairFirst p) (londonPairSecond p):=by
  rw [london_offdiag_sum_full]
  have H:(∑i:S,∑j:S,if i=j then (0:ℝ) else f i j)=
      (∑i:S,∑j:S,if i < j then f i j else 0)+(∑i:S,∑j:S,if j < i then f j i else 0):=by
    simp only [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h|h|h
    · simp [h,ne_of_lt h,not_lt_of_ge h.le]
    · subst j;simp
    · simp [h,ne_of_gt h,not_lt_of_ge h.le,hS i j]
  have H2:(∑i:S,∑j:S,if j < i then f j i else 0)=
      ∑i:S,∑j:S,if i < j then f i j else 0:=by rw [Finset.sum_comm]
  rw [H,H2,show (1/2:ℝ)*((∑i:S,∑j:S,if i < j then f i j else 0)+(∑i:S,∑j:S,if i < j then f i j else 0))=∑i:S,∑j:S,if i < j then f i j else 0 by ring]
  rw [←Fintype.sum_prod_type (fun p:S×S=>if p.1 < p.2 then f p.1 p.2 else 0),←Finset.sum_filter]
  exact Finset.sum_subtype _ (fun p=>by simp) (fun p:S×S=>f p.1 p.2)

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

lemma london_full_neutral_ordered_pairs (y x:S→E):
    londonFullNeutralPotential y x=londonGroupNeutralPotential y londonPairFirst londonPairSecond x:=by
  unfold londonFullNeutralPotential londonGroupNeutralPotential
  apply london_ordered_pair_sum
  intro i j
  rw [london_neutral_pair_swap (y j-y i) (x i) (x j)]
  congr 1;abel

#print axioms london_ordered_pair_sum
#print axioms london_full_neutral_ordered_pairs
end
end LondonLower
