import RubinsteinDukeOneMarkTotalVariation

open Finset
open scoped BigOperators
namespace RubinsteinDuke

/-- The actual occupied-site rank, shifted to the zero-based finite
index. Its bijection proves that uniform occupied sites and uniform ranks
are precisely the same conditional mark law. -/
noncomputable def rdActualRankIndex {n:ℕ}(S:Finset (Fin (n+1)))(i:{i//i∈S}):Fin S.card:=
  ⟨actualRank S i.val-1,by
    have H:=actualRank_valid S i.val i.property
    omega⟩

theorem rd_actual_rank_strict {n:ℕ}(S:Finset (Fin (n+1))){i j:Fin (n+1)}
    (hi:i∈S)(hj:j∈S)(h:i<j):actualRank S i<actualRank S j:=by
  have hb:S.filter (· < i)⊆S.filter (· < j):=by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans h⟩
  have hsub:S.filter (· < i)⊂S.filter (· < j):=(Finset.ssubset_iff_of_subset hb).mpr
    ⟨i,mem_filter.mpr ⟨hi,h⟩,by simp⟩
  unfold actualRank
  exact Nat.add_lt_add_right (Finset.card_lt_card hsub) 1

theorem rd_rank_index_injective {n:ℕ}(S:Finset (Fin (n+1))):
    Function.Injective (rdActualRankIndex S):=by
  intro i j he
  have hRank:actualRank S i.val-1=actualRank S j.val-1:=congrArg Fin.val he
  have H1:=actualRank_valid S i.val i.property
  have H2:=actualRank_valid S j.val j.property
  apply Subtype.ext
  rcases lt_trichotomy i.val j.val with h|h|h
  · have H:=rd_actual_rank_strict S i.property j.property h
    omega
  · exact h
  · have H:=rd_actual_rank_strict S j.property i.property h
    omega

noncomputable def rdUniformRankEquiv {n:ℕ}(S:Finset (Fin (n+1))):{i//i∈S}≃Fin S.card:=
  Equiv.ofBijective (rdActualRankIndex S) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rd_rank_index_injective S,by rw [Fintype.card_coe,Fintype.card_fin]⟩)

noncomputable def rdUniformMarkAverage (n:ℕ)(G:RDOneMark n→ℝ)(S:Finset (Fin (n+1))):ℝ:=
  (∑ i:{i//i∈S},G (rdOccMarkEquiv n ⟨S,i⟩))/(S.card:ℝ)

theorem rd_uniform_mark_average_rank_formula (n:ℕ)(G:RDOneMark n→ℝ)(S:Finset (Fin (n+1))):
    rdUniformMarkAverage n G S=(∑ r:Fin S.card,G (rdOccMarkEquiv n ⟨S,(rdUniformRankEquiv S).symm r⟩))/(S.card:ℝ):=by
  unfold rdUniformMarkAverage
  congr 1
  exact ((rdUniformRankEquiv S).symm.sum_comp (fun i:{i//i∈S}=>G (rdOccMarkEquiv n ⟨S,i⟩))).symm

theorem rd_uniform_mark_sum_eq_card_mul_average (n:ℕ)(G:RDOneMark n→ℝ)(S:Finset (Fin (n+1))):
    (∑ i:{i//i∈S},G (rdOccMarkEquiv n ⟨S,i⟩))=(S.card:ℝ)*rdUniformMarkAverage n G S:=by
  unfold rdUniformMarkAverage
  by_cases h:S.card=0
  · have hE:S=∅:=Finset.card_eq_zero.mp h
    subst S
    simp
  · have hh:(S.card:ℝ)≠0:=by exact_mod_cast h
    field_simp [hh]

theorem rd_uniform_mark_average_bounds (n:ℕ)(G:RDOneMark n→ℝ)
    (hG:∀ p,0≤G p ∧ G p≤1)(S:Finset (Fin (n+1))):
    0≤rdUniformMarkAverage n G S ∧ rdUniformMarkAverage n G S≤1:=by
  unfold rdUniformMarkAverage
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun i _=>(hG _).1)) (Nat.cast_nonneg _)
  · by_cases h:S.card=0
    · simp [h]
    · have hpos:0<(S.card:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero h
      apply (div_le_iff₀ hpos).mpr
      calc
        _≤∑ _i:{i//i∈S},(1:ℝ):=Finset.sum_le_sum (fun i _=>(hG _).2)
        _=_:=by simp [Fintype.card_coe]

/-- Conditional on occupancy, normalized one-mark weighted expectation
is exactly uniform over the actual rank bijection. Thus every bounded
future survival test can use the stationary product initial occupancy
at the previously proved total-variation cost, even when empty
occupation is assigned zero survival. -/
theorem rd_one_mark_weighted_uniform_rank (n:ℕ)(d:ℝ)(G:RDOneMark n→ℝ):
    (∑ p:RDOneMark n,markWeight d p*G p)=
      ∑ p:RDOneMark n,markWeight d p*rdUniformMarkAverage n G p.val.1:=by
  classical
  have h1: (∑ p:RDOneMark n,markWeight d p*G p)=
      ∑ S:Finset (Fin (n+1)),markWeight d (unmarkedState S)*(∑ i:{i//i∈S},G (rdOccMarkEquiv n ⟨S,i⟩)):=by
    have H:=(rdOccMarkEquiv n).sum_comp (fun p:RDOneMark n=>markWeight d p*G p)
    rw [Fintype.sum_sigma] at H
    rw [←H]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  have h2: (∑ p:RDOneMark n,markWeight d p*rdUniformMarkAverage n G p.val.1)=
      ∑ S:Finset (Fin (n+1)),markWeight d (unmarkedState S)*((S.card:ℝ)*rdUniformMarkAverage n G S):=by
    have H:=(rdOccMarkEquiv n).sum_comp (fun p:RDOneMark n=>markWeight d p*rdUniformMarkAverage n G p.val.1)
    rw [Fintype.sum_sigma] at H
    rw [←H]
    apply Finset.sum_congr rfl
    intro S _
    have E:∀ i:{i//i∈S},markWeight d (rdOccMarkEquiv n ⟨S,i⟩)*rdUniformMarkAverage n G (rdOccMarkEquiv n ⟨S,i⟩).val.1=
        markWeight d (unmarkedState S)*rdUniformMarkAverage n G S:=by intro i;rfl
    simp_rw [E]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    ring
  rw [h1,h2]
  apply Finset.sum_congr rfl
  intro S _
  rw [rd_uniform_mark_sum_eq_card_mul_average]

theorem rd_one_mark_mean_survival_product_start_tv (n:ℕ)(d t:ℝ)(hd:0<d)(ht:0≤t):
    |rdOneMarkMeanSurvival n d t-rdExpectation (occDensity d)
       (rdUniformMarkAverage n (rdOneMarkSurvival n d t))|≤
         Real.sqrt (rdLength n*occDensity d*(1-occDensity d))/(2*occDensity d*rdLength n):=by
  have H:=rd_one_mark_occupation_tv_bound n d hd (rdUniformMarkAverage n (rdOneMarkSurvival n d t))
    (rd_uniform_mark_average_bounds n _ (rd_one_mark_survival_bounds n d t hd.le ht))
  have E:rdOneMarkMeanSurvival n d t=rdOneMarkOccupationExpectation n d
       (rdUniformMarkAverage n (rdOneMarkSurvival n d t)):=by
    unfold rdOneMarkMeanSurvival rdOneMarkOccupationExpectation
    rw [rd_one_mark_weighted_uniform_rank]
  rwa [E]

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_actual_rank_strict
#print axioms RubinsteinDuke.rd_rank_index_injective
#print axioms RubinsteinDuke.rd_uniform_mark_average_rank_formula
#print axioms RubinsteinDuke.rd_uniform_mark_sum_eq_card_mul_average
#print axioms RubinsteinDuke.rd_uniform_mark_average_bounds
#print axioms RubinsteinDuke.rd_one_mark_weighted_uniform_rank
#print axioms RubinsteinDuke.rd_one_mark_mean_survival_product_start_tv
