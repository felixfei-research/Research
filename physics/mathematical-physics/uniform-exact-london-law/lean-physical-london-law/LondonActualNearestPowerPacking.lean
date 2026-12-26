import LondonActualInversePowerTailPacking

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]

def londonNearestDist (y:S→E) (i:S) : ℝ :=
  sInf (Set.range (fun j : {j:S//j≠i}=>dist (y i) (y j)))

/-- The actual nearest-neighbor distance is positive, attained at some
other nucleus, and bounded by all other distances. -/
theorem actual_london_nearest_distance (y:S→E)
    (hOther:∀i:S,∃j:S,j≠i){R:ℝ}(hR:0<R)
    (hsep:∀i j:S,i≠j→R≤dist (y i) (y j))(i:S):
    R≤londonNearestDist y i ∧
    (∀j:S,j≠i→londonNearestDist y i≤dist (y i) (y j)) ∧
    ∃j:S,j≠i ∧ londonNearestDist y i=dist (y i) (y j):=by
  classical
  obtain ⟨j,hj⟩:=hOther i
  have hN:(Finset.univ.erase i).Nonempty:=⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩⟩
  obtain ⟨j',hj',hMin⟩:=Finset.exists_min_image (Finset.univ.erase i) (fun j=>dist (y i) (y j)) hN
  have hj'ne: j'≠i:=(Finset.mem_erase.mp hj').1
  have hMin':∀j:S,j≠i→dist (y i) (y j')≤dist (y i) (y j):=
    fun j hj=>hMin j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
  have hEq:londonNearestDist y i=dist (y i) (y j'):=by
    unfold londonNearestDist
    apply le_antisymm
    · apply csInf_le
      · exact ⟨dist (y i) (y j'),fun x hx=>by
          obtain ⟨⟨k,hk⟩,rfl⟩:=hx
          exact hMin' k hk⟩
      · exact ⟨⟨j',hj'ne⟩,rfl⟩
    · have hNE : (Set.range (fun j : {j:S//j≠i}=>dist (y i) (y j))).Nonempty := ⟨dist (y i) (y j'),⟨⟨j',hj'ne⟩,rfl⟩⟩
      apply le_csInf hNE
      rintro x ⟨⟨k,hk⟩,rfl⟩
      exact hMin' k hk
  rw [hEq]
  exact ⟨hsep i j' hj'ne.symm,hMin',j',hj'ne,rfl⟩

include μ in
/-- Real inverse power row bounds for uniformly separated sites for
every exponent k>3. -/
theorem actual_london_power_row (hDim:Module.finrank ℝ E=3)(y:S→E)
    {R:ℝ}(hR:0<R)(hsep:∀i j:S,i≠j→R≤dist (y i) (y j))
    {k:ℕ}(hk:3<k)(i:S):
    (∑j∈Finset.univ.erase i,dist (y i) (y j)^(-(k:ℝ)))≤
       (3*(2:ℝ)^(2*k)/((k:ℝ)-3))*R^(-(k:ℝ)):=by
  let T:=Finset.univ.erase i
  have h:=actual_london_separated_power_tail μ hDim T (fun j:S=>y j-y i) hR le_rfl
    (fun j _ l _ hjl=>by rw [dist_sub_right]; exact hsep j l hjl)
    (fun j hj=>by rw [←dist_eq_norm,dist_comm]; exact hsep i j (Finset.mem_erase.mp hj).1.symm) hk
  simp only [←dist_eq_norm] at h
  simp_rw [dist_comm _ (y i)] at h
  rw [mul_assoc,←Real.rpow_add hR,show (-(3:ℝ))+(3-(k:ℝ))=-(k:ℝ) by ring] at h
  exact h

/-- One nearest pair selected at each nucleus costs at most twice the
 actual total pair weight. -/
theorem actual_london_nearest_weight_le (y:S→E)(s:S→ℝ)
    (hAtt:∀i:S,∃j:S,j≠i ∧ s i=dist (y i) (y j)):
    (∑i,(s i^6)⁻¹)≤2*londonWeight (fun i j=>dist (y i) (y j)):=by
  unfold londonWeight orderedPairWeight
  rw [show (2:ℝ)=2 by rfl,←mul_assoc]
  norm_num
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨j,hj,hEq⟩:=hAtt i
  rw [hEq]
  exact Finset.single_le_sum (f:=fun j=>((dist (y i) (y j))^6)⁻¹) (fun j _=>by positivity)
    (Finset.mem_univ j)

include μ in
/-- Endpoint-specific tail for sites assigned to the smaller nearest
 spacing. Actual points in this collection are mutually s_i-separated. -/
theorem actual_london_nearest_associated_tail (hDim:Module.finrank ℝ E=3)(y:S→E)(s:S→ℝ)
    (hs:∀i:S,0<s i)(hNearest:∀i j:S,j≠i→s i≤dist (y i) (y j))
    {Q:ℝ}(hQ:1≤Q)(i:S):
    (∑j∈Finset.univ.filter (fun j=>s i≤s j ∧ Q*s i<dist (y i) (y j)),((dist (y i) (y j))^6)⁻¹) ≤
      (4096:ℝ)*Q^(-3:ℝ)*(s i^6)⁻¹:=by
  classical
  let T:=Finset.univ.filter (fun j=>s i≤s j ∧ Q*s i<dist (y i) (y j))
  have hp:0<Q:=zero_lt_one.trans_le hQ
  have hQs:s i≤Q*s i:=by nlinarith only [hs i,hQ]
  have h:=actual_london_separated_power_tail μ hDim T (fun j:S=>y j-y i) (hs i) hQs
    (fun j hj l hl hjl=>by rw [dist_sub_right];exact ((Finset.mem_filter.mp hj).2.1).trans (hNearest j l hjl.symm))
    (fun j hj=>by rw [←dist_eq_norm,dist_comm];exact (Finset.mem_filter.mp hj).2.2.le) (k:=6) (by norm_num)
  simp only [←dist_eq_norm] at h
  simp_rw [dist_comm _ (y i),Real.rpow_neg (dist_nonneg : 0≤dist (y i) _),Real.rpow_natCast] at h
  norm_num at h
  calc
    _≤_:=h
    _=_:=by rw [Real.rpow_neg hp.le]; norm_num; field_simp [ne_of_gt hp,ne_of_gt (hs i)]

#print axioms actual_london_nearest_distance
#print axioms actual_london_power_row
#print axioms actual_london_nearest_weight_le
#print axioms actual_london_nearest_associated_tail
end
end LondonLower
