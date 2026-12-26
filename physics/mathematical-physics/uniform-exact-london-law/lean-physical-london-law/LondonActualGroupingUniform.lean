import LondonActualFiniteGrouping
universe u
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

/-- Full quantitative bounded-grouping statement of the physical
arbitrary-number uniform London paper (Section 2). For each tolerance
there is an atom-count- and geometry-independent natural group size,
and every finite R-separated physical nuclear configuration admits a
partition into groups of that size retaining at least (1-ε)W6. -/
theorem actual_london_uniform_bounded_grouping_all (μ:Measure LondonSpace)[IsAddHaarMeasure μ]
    {ε:ℝ}(hε:0<ε):
    ∃N:ℕ, ∀(S:Type u) [Fintype S] [DecidableEq S],∀(y:S→LondonSpace){R:ℝ},0<R→
      (∀i:S,∃j:S,j≠i)→(∀i j:S,i≠j→R≤dist (y i) (y j))→
      ∃g:S→ℤ×(Fin 3→ℤ),
        (∀i:S,(Finset.univ.filter (fun j=>g j=g i)).card≤N) ∧
        (1-ε)*londonWeight (fun i j=>dist (y i) (y j))≤
          (1/2:ℝ)*(∑i,∑j,if g i=g j then (dist (y i) (y j)^6)⁻¹ else 0):=by
  classical
  let Q:ℝ:=1+24576/ε
  have hQ:1≤Q:=by unfold Q; exact le_add_of_nonneg_right (by positivity)
  have hQp:0<Q:=zero_lt_one.trans_le hQ
  have hQ3:Q≤Q^3:=by
    have h:=pow_le_pow_right₀ hQ (show 1≤(3:ℕ) by omega)
    simpa using h
  have hεQ:24576<ε*Q:=by
    unfold Q
    rw [mul_add,mul_div_cancel₀ 24576 hε.ne'] 
    linarith
  have hQerr:8192*Q^(-3:ℝ)≤ε/3:=by
    rw [Real.rpow_neg hQp.le]
    norm_num
    rw [←div_eq_mul_inv,div_le_iff₀ (by positivity:0<Q^3)]
    have H:=mul_le_mul_of_nonneg_left hQ3 hε.le
    linarith only [hεQ,H]
  obtain ⟨m,hm⟩:=exists_nat_gt (3*(Real.log Q+1)/ε)
  have hmR:0<(m:ℝ):=by
    have H:0≤3*(Real.log Q+1)/ε:=by have :=Real.log_nonneg hQ; positivity
    exact H.trans_lt hm
  have hmI:0<(m:ℤ):=by exact_mod_cast hmR
  have hmErr:(Real.log Q+1)/(m:ℝ)≤ε/3:=by
    have H:3*(Real.log Q+1)<(m:ℝ)*ε:=(div_lt_iff₀ hε).1 hm
    rw [div_le_iff₀ hmR]
    linarith only [H,mul_comm (m:ℝ) ε]
  obtain ⟨M,hM⟩:=exists_nat_gt (9*(Q*Real.exp (m:ℝ)+1)/ε)
  have hMR:0<(M:ℝ):=by
    have H:0≤9*(Q*Real.exp (m:ℝ)+1)/ε:=by positivity
    exact H.trans_lt hM
  have hMI:0<(M:ℤ):=by exact_mod_cast hMR
  have hMErr:3*(Q*Real.exp (m:ℝ)+1)/(M:ℝ)≤ε/3:=by
    have H:9*(Q*Real.exp (m:ℝ)+1)<(M:ℝ)*ε:=(div_lt_iff₀ hε).1 hM
    rw [div_le_iff₀ hMR]
    linarith only [H,mul_comm (M:ℝ) ε]
  refine ⟨(6*M+1)^3,?_⟩
  intro S _ _ y R hR hOther hsep
  obtain ⟨g,hGroups,hLoss⟩:=actual_london_explicit_bounded_grouping μ y hR hOther hsep hQ hmI hMI
  simp only [Int.cast_natCast] at hGroups hLoss
  refine ⟨g,?_,?_⟩
  · intro i
    exact_mod_cast hGroups i
  · let w:=fun i j:S=>(dist (y i) (y j)^6)⁻¹
    let W:=londonWeight (fun i j=>dist (y i) (y j))
    have hW:0≤W:=actual_london_weight_nonnegative _
    have hd:∀i,w i i=0:=by intro i; simp [w]
    have hSum:(∑i,∑j,w i j)=2*W:=by
      unfold W londonWeight orderedPairWeight
      change _=2*(1/2*(∑i,∑j∈Finset.univ.erase i,w i j))
      have he:∀i,(∑j,w i j)=(∑j∈Finset.univ.erase i,w i j):=by
        intro i
        rw [←Finset.sum_erase_add Finset.univ (w i) (Finset.mem_univ i),hd,add_zero]
      simp_rw [he]
      ring
    have hCoeff: 8192*Q^(-3:ℝ)+(Real.log Q+1)/(m:ℝ)+3*(Q*Real.exp (m:ℝ)+1)/(M:ℝ)≤ε:=by linarith only [hQerr,hmErr,hMErr]
    have hE: (1/2:ℝ)*(∑i,∑j,if g i≠g j then w i j else 0)≤ε*W:=
      hLoss.trans (mul_le_mul_of_nonneg_right hCoeff hW)
    have H: (∑i,∑j,if g i≠g j then w i j else 0)+(∑i,∑j,if g i=g j then w i j else 0)=2*W:=by
      rw [←hSum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h:g i=g j <;> simp [h]
    change (1-ε)*W≤_
    linarith only [H,hE]

/-- Finite realized group set for the R17 geometric grouping; each
physical fiber has at most N sites, so its exact once-per-pair
index type has at most N² elements, uniform in atom count.
The retained weight is exactly the original geometric retention
sum, not an approximation or user-imposed new grouping. -/
theorem actual_london_realized_grouping_all (μ:Measure LondonSpace)[IsAddHaarMeasure μ]
    {ε:ℝ}(hε:0<ε):
    ∃N:ℕ,∀(S:Type u) [Fintype S] [LinearOrder S],∀(y:S→LondonSpace){R:ℝ},0<R→
      (∀i:S,∃j:S,j≠i)→(∀i j:S,i≠j→R≤dist (y i) (y j))→
      ∃g:S→LondonBinLabel,
        (∀k:LondonRealizedBins g,Fintype.card (LondonOrderedPair (LondonGroupSites (londonRealizedBin g) k))≤N^2) ∧
        (1-ε)*londonWeight (fun i j=>dist (y i) (y j))≤londonPartitionPairWeight (londonRealizedBin g) y:=by
  obtain ⟨N,hN⟩:=actual_london_uniform_bounded_grouping_all μ hε
  refine ⟨N,?_⟩
  intro S _ _ y R hR hOther hsep
  obtain ⟨g,hCard,hInternal⟩:=hN S y hR hOther hsep
  refine ⟨g,?_,?_⟩
  · intro k
    let q:=londonRealizedBin g
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp k.2
    have hq:q i=k:=Subtype.ext hi
    have hCardFiber:Fintype.card (LondonGroupSites q k)≤N:=by
      rw [←hq,Fintype.card_subtype]
      have hEq:(Finset.univ.filter (fun j:S=>q j=q i))=(Finset.univ.filter (fun j=>g j=g i)):=by
        ext j
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩
      rw [hEq]
      exact hCard i
    have H:=Fintype.card_subtype_le (fun p:LondonGroupSites q k×LondonGroupSites q k=>p.1<p.2)
    rw [Fintype.card_prod] at H
    exact H.trans (by rw [pow_two];gcongr)
  · rw [(actual_london_partition_pair_weight (londonRealizedBin g) y).1]
    have hEq:∀i j:S,londonRealizedBin g i=londonRealizedBin g j↔g i=g j:=
      fun i j=>⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩
    simp_rw [hEq]
    exact hInternal

#print axioms actual_london_uniform_bounded_grouping_all
#print axioms actual_london_realized_grouping_all
end
end LondonLower
