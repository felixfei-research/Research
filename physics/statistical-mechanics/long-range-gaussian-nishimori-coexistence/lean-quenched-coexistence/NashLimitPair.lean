import NashTranslatedLimit
import NashFiniteJointTests
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def spinPairCC (i j : ℤ) : CTest :=
  ⟨⟨fun p => sign (p.2 i)*sign (p.2 j),
    ((continuous_of_discreteTopology (f:=sign)).comp ((continuous_apply i).comp continuous_snd)).mul
    ((continuous_of_discreteTopology (f:=sign)).comp ((continuous_apply j).comp continuous_snd))⟩,
    HasCompactSupport.of_compactSpace _⟩

lemma spinPairCC_abs (i j : ℤ) (p : CompactJoint) : |spinPairCC i j p|=1 := by
  change |sign (p.2 i)*sign (p.2 j)|=1
  rw [abs_mul,sign_abs,sign_abs,mul_one]

/-- Exact position of the internal translated test in the original box. -/
lemma embedded_translated_pair {n : ℕ} (α β : ℝ) {i j : ℤ} (t : ℕ)
    (hi : 0 ≤ i + t ∧ i + t<n) (hj : 0 ≤ j + t ∧ j + t<n) :
    let a : Fin n := ⟨(i + t).toNat,by omega⟩
    let b : Fin n := ⟨(j + t).toNat,by omega⟩
    (∫ p,spinPairCC i j (compactMove t p) ∂compactNishimoriJoint n α β) =
    ∫ J,physicalGibbs β J a b ∂physicalLaw n α β := by
  dsimp only
  rw [compactNishimoriJoint]
  have hm : Measurable (fun p=>spinPairCC i j (compactMove t p)) :=
    (spinPairCC i j).continuous.measurable.comp (compactMove_cont t).measurable
  rw [integral_map compactJoint_continuous.measurable.aemeasurable hm.aestronglyMeasurable]
  change (∫ p,sign (p.2 (i + t))*sign (p.2 (j + t)) ∂finiteJoint n α β) = _
  have H := finiteJoint_actual_pair n α β
    (⟨(i + t).toNat,by omega⟩ : Fin n) (⟨(j + t).toNat,by omega⟩ : Fin n)
  have E (z : ℤ) (hz : 0 ≤ z) (hn : z<n) : insideSite (⟨z.toNat,by omega⟩ : Fin n)=z := by
    unfold insideSite
    exact Int.toNat_of_nonneg hz
  rw [E _ hi.1 hi.2, E _ hj.1 hj.2] at H
  exact H

lemma shiftedAverage_pair_bound (α β : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (ht : ∀ k,neededTailLog k ≤ β^2*edgeScale α k)
    (i j : ℤ) (d k : ℕ) (hd : -(d:ℤ) ≤ i ∧ i ≤ d ∧ -(d:ℤ) ≤ j ∧ j ≤ d)
    (hn : 2*d ≤ length k) :
    (1/4:ℝ) - ((4*d:ℕ):ℝ)*(length k:ℝ)⁻¹  ≤ 
      ∫ p,spinPairCC i j p ∂shiftedAverage (compactNishimoriJoint (length k) α β) (length k) := by
  let n := length k
  let G := Finset.Ico d (n-d)
  let R := Finset.range n
  let B := R \ G
  let u t := ∫ p,spinPairCC i j (compactMove (t:ℤ) p) ∂compactNishimoriJoint n α β
  have hb0 (t : ℕ) : -1 ≤ u t := by
    have H := norm_integral_le_of_norm_le_const (μ:=compactNishimoriJoint n α β)
      (C:=1) (f:=fun p=>spinPairCC i j (compactMove (t:ℤ) p))
      (Eventually.of_forall (fun p=>by rw [Real.norm_eq_abs,spinPairCC_abs]))
    have H' : |u t| ≤ 1 := by simpa [u,Real.norm_eq_abs] using H
    exact (abs_le.mp H').1
  have hG : G⊆R := by
    intro t ht
    have HH := Finset.mem_Ico.mp ht
    exact Finset.mem_range.mpr (by omega)
  have hgood (t : ℕ) (htG : t∈G) : (1/4:ℝ) ≤ u t := by
    have HE := Finset.mem_Ico.mp htG
    have Hi : 0 ≤ i + t ∧ i + t<n := by omega
    have Hj : 0 ≤ j + t ∧ j + t<n := by omega
    have H := embedded_translated_pair α β t Hi Hj
    dsimp only at H
    change (1/4:ℝ) ≤ ∫ p,spinPairCC i j (compactMove t p) ∂compactNishimoriJoint n α β
    rw [H]
    exact physical_full_block_pair_nonzero ha hb ht k _ _
  have trG : (G.card:ℝ)*(1/4)  ≤  ∑ t ∈ G,u t := by
    simpa using (Finset.sum_le_sum (s:=G) (fun t ht=>hgood t ht))
  have trB : -(B.card:ℝ) ≤  ∑ t ∈ B,u t := by
    simpa using (Finset.sum_le_sum (s:=B) (fun t _=>hb0 t))
  have EC : G.card=n-2*d := by
    simp [G,Nat.card_Ico]
    omega
  have EB : B.card=2*d := by
    rw [Finset.card_sdiff_of_subset hG,Finset.card_range,EC]
    omega
  have hsum : (∑ t ∈ G,u t)+(∑ t ∈ B,u t) = ∑ t ∈ R,u t := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff : Disjoint G (R \ G))]
    rw [Finset.union_sdiff_of_subset hG]
  have hN : (0:ℝ)<n := by exact_mod_cast length_pos k
  have nb : (2:ℝ)*d ≤ n := by exact_mod_cast hn
  rw [EC,Nat.cast_sub hn,Nat.cast_mul,Nat.cast_ofNat] at trG
  rw [EB,Nat.cast_mul,Nat.cast_ofNat] at trB
  have LL : (n:ℝ)*(1/4)-4*(d:ℝ) ≤ ∑ t ∈ R,u t := by linarith
  have LB := mul_le_mul_of_nonneg_left LL (inv_nonneg.mpr hN.le)
  have E : (n:ℝ)⁻¹ * ((n:ℝ)*(1/4)-4*(d:ℝ)) =
      1/4 - (((4*d:ℕ):ℝ))*(n:ℝ)⁻¹ := by push_cast; field_simp <;> ring
  rw [E] at LB
  let f := BoundedContinuousFunction.mkOfCompact (spinPairCC i j).toContinuousMap
  change _  ≤  ∫ p,f p ∂shiftedAverage (compactNishimoriJoint n α β) n
  rw [shiftedAverage_integral _ (length_pos k).ne' f]
  exact LB

/-- The actual stationary translated limit retains a positive two-point function
for each prescribed pair, not just an averaged order parameter. -/
theorem limit_all_pairs_positive (α β : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (ht : ∀ k,neededTailLog k ≤ β^2*edgeScale α k)
    {P : Measure CompactJoint} {F : Ultrafilter ℕ} (hF : (F:Filter ℕ) ≤ atTop)
    (h : ∀ f : CTest, Tendsto (fun k=>∫ p,f p
        ∂shiftedAverage (compactNishimoriJoint (length k) α β) (length k))
          (F:Filter ℕ) (𝓝 (∫ p,f p ∂P))) (i j : ℤ) :
    (1/4:ℝ) ≤  ∫ p,spinPairCC i j p ∂P := by
  let d := i.natAbs+j.natAbs
  have hd : -(d:ℤ) ≤ i ∧ i ≤ d ∧ -(d:ℤ) ≤ j ∧ j ≤ d := by
    dsimp [d]
    omega
  have E : Tendsto (fun k=>((length k:ℝ))⁻¹) (F:Filter ℕ) (𝓝 0) :=
    (tendsto_inverse_atTop_nhds_zero_nat.comp full_length_atTop).mono_left hF
  have L : Tendsto (fun k=>(1/4:ℝ)-((4*d:ℕ):ℝ)*(length k:ℝ)⁻¹) (F:Filter ℕ) (𝓝 (1/4:ℝ)) := by
    simpa using tendsto_const_nhds.sub (E.const_mul ((4*d:ℕ):ℝ))
  apply le_of_tendsto_of_tendsto L (h (spinPairCC i j))
  filter_upwards [hF ((tendsto_atTop.mp full_length_atTop) (2*d))] with k hk
  exact shiftedAverage_pair_bound α β ha hb ht i j d k hd hk

#print axioms limit_all_pairs_positive
end NishimoriCoexistence
