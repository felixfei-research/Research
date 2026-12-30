import ASEP1DActualRankJump
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
def strictBetweenCount (ζ:ℤ→Bool) (a b:ℤ):ℤ:=
  ∑x∈Finset.Ioo (min a b) (max a b),occupationInt ζ x
def ordinaryRankIncrement (ζ:ℤ→Bool) (X a z:ℤ):ℤ:=
  if X=a then (if 0<z then strictBetweenCount ζ a (a+z) else -strictBetweenCount ζ a (a+z))
  else -jumpCurrent X a (a+z)
theorem intervalCount_right (ζ:ℤ→Bool) (a b:ℤ) (h:a<b):
    orderedIntervalCount ζ a b=∑r∈Finset.Ioc a b,occupationInt ζ r:=by
  unfold orderedIntervalCount
  rw [min_eq_left h.le,max_eq_right h.le]
  apply Finset.sum_congr rfl
  intro r hr
  have hm:=Finset.mem_Ioc.mp hr
  simp [intervalCutWeight,leftIndicator,hm.2,not_le.mpr hm.1]
theorem intervalCount_left (ζ:ℤ→Bool) (a b:ℤ) (h:b<a):
    orderedIntervalCount ζ a b= -(∑r∈Finset.Ioc b a,occupationInt ζ r):=by
  have he:=orderedIntervalCount_add ζ a b a
  rw [orderedIntervalCount_same,intervalCount_right ζ b a h] at he
  omega
theorem tagRank_overtake (ζ:ℤ→Bool) (a z:ℤ) (hz:z≠0) (ha:ζ a=true) (hb:ζ (a+z)=false):
    orderedIntervalCount (ordinaryJump ζ a (a+z)) a (a+z)-jumpCurrent a a (a+z)=
      if 0<z then strictBetweenCount ζ a (a+z) else -strictBetweenCount ζ a (a+z):=by
  have H:=localCutConservation ζ a (a+z) a (a+z) ha hb
  by_cases hz':0<z
  · have hab:a<a+z:=by omega
    have hJ:jumpCurrent (a+z) a (a+z)=0:=by simp [jumpCurrent,leftIndicator,hab.le]
    rw [hJ] at H
    have he:orderedIntervalCount ζ a (a+z)=strictBetweenCount ζ a (a+z):=by
      rw [intervalCount_right ζ a (a+z) hab,Finset.Ioc_eq_cons_Ioo hab,Finset.sum_cons]
      simp [strictBetweenCount,occupationInt,hb,min_eq_left hab.le,max_eq_right hab.le]
    rw [if_pos hz',←he]
    omega
  · have hab:a+z<a:=by omega
    have hJ:jumpCurrent (a+z) a (a+z)= -1:=by simp [jumpCurrent,leftIndicator,not_le.mpr hab]
    rw [hJ] at H
    have he:orderedIntervalCount ζ a (a+z)= -strictBetweenCount ζ a (a+z)-1:=by
      rw [intervalCount_left ζ a (a+z) hab,Finset.Ioc_eq_cons_Ioo hab,Finset.sum_cons]
      simp [strictBetweenCount,occupationInt,ha,min_eq_right hab.le,max_eq_left hab.le]
      ring
    rw [if_neg hz']
    omega
theorem actualOrdinaryRankOvertakeAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa ∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,0<t→
      (actualOrderRank S a t=rankBefore S a t∨
       ∃u z:ℤ,legalArrowAt S a t u z∧
        actualOrderRank S a t-rankBefore S a t=ordinaryRankIncrement (labLeft S a t) (tagLeft S a t) u z):=by
  filter_upwards [actualLabJump_leftValueAE S hS ρ hρ hρ1 p hp,actualRankJump_formulaAE S hS ρ hρ hρ1 p hp] with a hj hr
  intro t ht
  have H:=(hr t ht).2
  rcases hj t ht with he|⟨z,hz,u,hn,h1,h2,h3,h4⟩
  · apply Or.inl
    have hc:currentAt S a t (tagLeft S a t)=0:=dif_neg (noLegalArrow_if_unchanged S a t he.2)
    rw [he.1,orderedIntervalCount_same,hc] at H
    omega
  · right
    have he:legalArrowAt S a t u z:=⟨hz,hn,h1,h2,h3⟩
    refine ⟨u,z,he,?_⟩
    rw [currentAt_legal S a t (tagLeft S a t) u z he,h4,h3] at H
    unfold ordinaryRankIncrement
    by_cases hx:tagLeft S a t=u
    · rw [if_pos hx,hx] at H
      rw [if_pos hx]
      exact H.trans (tagRank_overtake (labLeft S a t) u z hn h1 h2)
    · rw [if_neg hx,orderedIntervalCount_same,zero_sub] at H
      simpa [hx] using H
#print axioms intervalCount_right
#print axioms intervalCount_left
#print axioms tagRank_overtake
#print axioms actualOrdinaryRankOvertakeAE
end
end ASEP1D
