import LondonActualMarginalMoment
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]
variable {P:Type*} [Fintype P] [DecidableEq P]
variable {G:Type*} [DecidableEq G]

def londonInternalPairRow (y:S→E)(g:S→G)(i:S):ℝ:=
  ∑j∈(Finset.univ.erase i).filter (fun j=>g i=g j),(dist (y i) (y j)^6)⁻¹

/-- Actual incident pair weights from a distinct unordered pair
enumeration cannot exceed the real within-group row. No abstract
degree bound or multiplicity premise beyond unique actual edges. -/
theorem actual_london_incident_pair_row
    (y:S→E)(g:S→G)(a b:P→S)(hpair:∀p,a p≠b p)
    (hUnique:∀p q,p≠q→({a p,b p}:Finset S)≠{a q,b q})
    (hGroup:∀p,g (a p)=g (b p))(k:S):
    londonIncidentPairWeight a b (fun i j=>dist (y i) (y j)) k≤londonInternalPairRow y g k:=by
  classical
  let I:=Finset.univ.filter (fun p=>k=a p∨k=b p)
  let target:Finset S:=(Finset.univ.erase k).filter (fun j=>g k=g j)
  let other:=fun p:P=>if k=a p then b p else a p
  have hSet:∀p∈I,({a p,b p}:Finset S)={k,other p} :=by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with h|h
    · simp [other,h]
    · have ha:k≠a p:=fun he=>hpair p (he.symm.trans h)
      simp [other,h,Ne.symm (hpair p),Finset.pair_comm]
  have hInject:Set.InjOn other (I:Set P):=by
    intro p hp q hq H
    by_contra h
    apply hUnique p q h
    rw [hSet p hp,hSet q hq,H]
  have hMembership:∀p∈I,other p∈target:=by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with h|h
    · simp [target,other,h,(hpair p).symm,hGroup p]
    · have ha:k≠a p:=fun he=>hpair p (he.symm.trans h)
      simp [target,other,h,Ne.symm (hpair p),hpair p,(hGroup p).symm]
  have hSub:I.image other⊆target:=Finset.image_subset_iff.mpr hMembership
  let w:=fun j:S=>(dist (y k) (y j)^6)⁻¹
  have he:∀p∈I,(dist (y (a p)) (y (b p))^6)⁻¹=w (other p):=by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with h|h
    · simp [other,w,h]
    · have ha:k≠a p:=fun he=>hpair p (he.symm.trans h)
      simp [other,w,h,Ne.symm (hpair p),dist_comm]
  change (∑p∈I,(dist (y (a p)) (y (b p))^6)⁻¹)≤∑j∈target,w j
  rw [Finset.sum_congr rfl he,←Finset.sum_image hInject]
  exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun j _ _=>by unfold w; positivity)

include μ in
/-- Actual group-incident physical weights and R-separated site
geometry give a count-independent cross-group remainder bound
with the real exponents R^(-11) times actual W6. -/
theorem actual_london_physical_cross_group_row_budget
    (hDim:Module.finrank ℝ E=3)(y:S→E)(g:S→G){R:ℝ}(hR:0<R)
    (hSep:∀i j:S,i≠j→R≤dist (y i) (y j)):
    let α:=londonInternalPairRow y g
    (1/2:ℝ)*(∑i,∑j∈(Finset.univ.erase i).filter (fun j=>g i≠g j),
      α i*α j*(dist (y i) (y j)^5)⁻¹)
    ≤6291456*(R^11)⁻¹*londonWeight (fun i j=>dist (y i) (y j)):=by
  classical
  let α:=londonInternalPairRow y g
  let W:=londonWeight (fun i j=>dist (y i) (y j))
  have hα:∀i,0≤α i:=by intro i; unfold α londonInternalPairRow; exact Finset.sum_nonneg (fun j _=>by positivity)
  have hαle:∀i,α i≤∑j∈Finset.univ.erase i,(dist (y i) (y j)^6)⁻¹:=by
    intro i
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _=>by positivity)
  have hRow6:∀i,(∑j∈Finset.univ.erase i,(dist (y i) (y j)^6)⁻¹)≤4096*(R^6)⁻¹:=by
    intro i
    have H:=actual_london_power_row μ hDim y hR hSep (k:=6) (by norm_num) i
    simp_rw [Real.rpow_neg (dist_nonneg : 0≤dist (y i) _),Real.rpow_natCast] at H
    rw [Real.rpow_neg hR.le,Real.rpow_natCast] at H
    norm_num at H
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j _ _=>by positivity)).trans H
  have hRow5:∀i,(∑j∈Finset.univ.erase i,(dist (y i) (y j)^5)⁻¹)≤1536*(R^5)⁻¹:=by
    intro i
    have H:=actual_london_power_row μ hDim y hR hSep (k:=5) (by norm_num) i
    simp_rw [Real.rpow_neg (dist_nonneg : 0≤dist (y i) _),Real.rpow_natCast] at H
    rw [Real.rpow_neg hR.le,Real.rpow_natCast] at H
    norm_num at H
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j _ _=>by positivity)).trans H
  have hαR:∀i,α i≤4096*(R^6)⁻¹:=fun i=>(hαle i).trans (hRow6 i)
  have hSum:(∑i,α i)≤2*W:=by
    unfold W londonWeight orderedPairWeight
    have H:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hαle i)
    linarith
  have hRow:∀i,(∑j∈(Finset.univ.erase i).filter (fun j=>g i≠g j),α i*α j*(dist (y i) (y j)^5)⁻¹)
    ≤α i*(4096*(R^6)⁻¹)*(1536*(R^5)⁻¹):=by
    intro i
    let T:=(Finset.univ.erase i).filter (fun j=>g i≠g j)
    have H1:(∑j∈T,(dist (y i) (y j)^5)⁻¹)≤1536*(R^5)⁻¹:=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _=>by positivity)).trans (hRow5 i)
    calc
      _≤∑j∈T,α i*(4096*(R^6)⁻¹)*(dist (y i) (y j)^5)⁻¹:=Finset.sum_le_sum (fun j _=>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hαR j) (hα i)) (by positivity))
      _≤_:=by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left H1 (mul_nonneg (hα i) (by positivity))
  have hTotal: (∑i,∑j∈(Finset.univ.erase i).filter (fun j=>g i≠g j),α i*α j*(dist (y i) (y j)^5)⁻¹)
    ≤(4096*(R^6)⁻¹)*(1536*(R^5)⁻¹)*(∑i,α i):=by
    calc
      _≤∑i,α i*(4096*(R^6)⁻¹)*(1536*(R^5)⁻¹):=Finset.sum_le_sum (fun i _=>hRow i)
      _=_:=by simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  change (1/2:ℝ)*(∑i,∑j∈(Finset.univ.erase i).filter (fun j=>g i≠g j),α i*α j*(dist (y i) (y j)^5)⁻¹)≤6291456*(R^11)⁻¹*W
  have hp:0≤(4096*(R^6)⁻¹)*(1536*(R^5)⁻¹):=by positivity
  have H:=mul_le_mul_of_nonneg_left (hTotal.trans (mul_le_mul_of_nonneg_left hSum hp)) (by norm_num:(0:ℝ)≤1/2)
  refine H.trans_eq ?_
  have he:(R^6)⁻¹*(R^5)⁻¹=(R^11)⁻¹:=by rw [←mul_inv,←pow_add]
  calc
    _=6291456*((R^6)⁻¹*(R^5)⁻¹)*W:=by ring
    _=_:=by rw [he]

/-- Actual cross-center Coulomb signed interaction. -/
def londonSignedCrossInteraction (y:S→E)(τ:S→E→ℝ)(i j:S):ℝ:=
  ∫p:E×E,τ i p.1*τ j p.2*‖y j-y i+p.2-p.1‖⁻¹ ∂μ.prod μ

include μ in
/-- Global relative upper energy budget reduced to the explicit
per-pair fourth-derivative moment bound; unlike earlier abstract
packing, actual physical geometry supplies the entire summation. -/
theorem actual_london_cross_group_energy_budget
    (hDim:Module.finrank ℝ E=3)(y:S→E)(g:S→G){R:ℝ}(hR:0<R)
    (hSep:∀i j:S,i≠j→R≤dist (y i) (y j))
    (τ:S→E→ℝ)(m:S→ℝ){A C:ℝ}(hA:0≤A)(hC:0≤C)
    (hm:∀i,0≤m i)(hMom:∀i,m i≤A*londonInternalPairRow y g i)
    (hPair:∀i j,i≠j→g i≠g j→
      |londonSignedCrossInteraction μ y τ i j|≤C*m i*m j*(dist (y i) (y j)^5)⁻¹):
    |(1/2:ℝ)*(∑i,∑j∈(Finset.univ.erase i).filter (fun j=>g i≠g j),
      londonSignedCrossInteraction μ y τ i j)|≤
      C*A^2*6291456*(R^11)⁻¹*londonWeight (fun i j=>dist (y i) (y j)):=by
  classical
  let α:=londonInternalPairRow y g
  let T:=fun i=>(Finset.univ.erase i).filter (fun j=>g i≠g j)
  let V:=londonSignedCrossInteraction μ y τ
  have hα:∀i,0≤α i:=by intro i; unfold α londonInternalPairRow; exact Finset.sum_nonneg (fun j _=>by positivity)
  have hEach:∀i j,j∈T i→|V i j|≤C*A^2*(α i*α j*(dist (y i) (y j)^5)⁻¹):=by
    intro i j hj
    obtain ⟨hne,hg⟩:=Finset.mem_filter.mp hj
    have H:=mul_le_mul (hMom i) (hMom j) (hm j) (mul_nonneg hA (hα i))
    have H2:=mul_le_mul_of_nonneg_left H hC
    have H3:=mul_le_mul_of_nonneg_right H2 (by positivity:(0:ℝ)≤(dist (y i) (y j)^5)⁻¹)
    have HP:=hPair i j (Finset.mem_erase.mp hne).1.symm hg
    exact HP.trans (by nlinarith only [H3])
  have hAbs:|(∑i,∑j∈T i,V i j)|≤∑i,∑j∈T i,|V i j|:=by
    calc
      _≤∑i,|(∑j∈T i,V i j)|:=Finset.abs_sum_le_sum_abs _ _
      _≤_:=Finset.sum_le_sum (fun i _=>Finset.abs_sum_le_sum_abs _ _)
  have H:(∑i,∑j∈T i,|V i j|)≤C*A^2*(∑i,∑j∈T i,α i*α j*(dist (y i) (y j)^5)⁻¹):=by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j hj=>hEach i j hj))
  have hBd:=actual_london_physical_cross_group_row_budget μ hDim y g hR hSep
  change (1/2:ℝ)*(∑i,∑j∈T i,α i*α j*(dist (y i) (y j)^5)⁻¹)≤_ at hBd
  change |(1/2:ℝ)*(∑i,∑j∈T i,V i j)|≤_
  rw [abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤1/2)]
  have H1:=mul_le_mul_of_nonneg_left (hAbs.trans H) (by norm_num:(0:ℝ)≤1/2)
  have H2:=mul_le_mul_of_nonneg_left hBd (by positivity:0≤C*A^2)
  nlinarith only [H1,H2]

#print axioms actual_london_incident_pair_row
#print axioms actual_london_physical_cross_group_row_budget
#print axioms actual_london_cross_group_energy_budget
end
end LondonLower
