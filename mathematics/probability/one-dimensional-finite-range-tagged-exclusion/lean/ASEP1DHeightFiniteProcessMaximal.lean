import ASEP1DHeightQuadraticDecomposition
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
theorem heightFinite_unionMeasure {Ω ι:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (S:Finset ι) (U:ι→Set Ω):
    μ (⋃i∈S,U i)≤∑i∈S,μ (U i):=by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have he:(⋃j∈insert i s,U j)=U i∪(⋃j∈s,U j):=by
      ext a
      simp only [Set.mem_iUnion,Finset.mem_insert,Set.mem_union]
      constructor
      · rintro ⟨j,hj,ha⟩
        rcases hj with rfl|hj
        · exact Or.inl ha
        · exact Or.inr ⟨j,hj,ha⟩
      · rintro (ha|⟨j,hj,ha⟩)
        · exact ⟨i,Or.inl rfl,ha⟩
        · exact ⟨j,Or.inr hj,ha⟩
    rw [he]
    exact (measure_union_le _ _).trans (add_le_add_left ih _)
theorem heightFiniteProcess_maximal {Ω ι:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (ρ:ℝ) (hρ:0≤ρ)
    (S:Finset ι) (b:ι→ℝ) (f:ι→Ω→NNReal→ℝ) (T:NNReal) (ε A:ℝ) (hε:0<ε) (hA:0≤A)
    (h:∀z∈S,ENNReal.ofReal ρ*μ {a|∃t:NNReal,t≤T∧ε/(1+∑z∈S,|b z|) < |f z a t|}≤ENNReal.ofReal A):
    ENNReal.ofReal ρ*μ {a|∃t:NNReal,t≤T∧ε < |∑z∈S,b z*f z a t|}≤ENNReal.ofReal ((S.card:ℝ)*A):=by
  let W:=∑z∈S,|b z|
  let δ:=ε/(1+W)
  let U:=fun z=>{a|∃t:NNReal,t≤T∧δ < |f z a t|}
  have hW:0≤W:=Finset.sum_nonneg fun _ _=>abs_nonneg _
  have hd:0≤δ:=by unfold δ;positivity
  have hs:{a|∃t:NNReal,t≤T∧ε < |∑z∈S,b z*f z a t|}⊆⋃z∈S,U z:=by
    intro a ha
    obtain ⟨t,ht,ha⟩:=ha
    by_contra hn
    have H(z:ι)(hz:z∈S):|f z a t|≤δ:=by
      by_contra h'
      exact hn (Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨hz,t,ht,lt_of_not_ge h'⟩⟩)
    have hh:|∑z∈S,b z*f z a t|≤W*δ:=by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      unfold W
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro z hz
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (H z hz) (abs_nonneg _)
    have hδ:W*δ≤ε:=by
      unfold δ
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (by positivity:0<1+W)).mpr
      nlinarith
    exact not_lt_of_ge (hh.trans hδ) ha
  calc
    _≤ENNReal.ofReal ρ*μ (⋃z∈S,U z):=mul_le_mul_left' (measure_mono hs) _
    _≤ENNReal.ofReal ρ*∑z∈S,μ (U z):=mul_le_mul_left' (heightFinite_unionMeasure μ S U) _
    _=∑z∈S,ENNReal.ofReal ρ*μ (U z):=Finset.mul_sum _ _ _
    _≤∑_z∈S,ENNReal.ofReal A:=Finset.sum_le_sum h
    _=_:=by simp [ENNReal.ofReal_mul, Nat.cast_nonneg, hA]
#print axioms heightFinite_unionMeasure
#print axioms heightFiniteProcess_maximal
end
end ASEP1D
