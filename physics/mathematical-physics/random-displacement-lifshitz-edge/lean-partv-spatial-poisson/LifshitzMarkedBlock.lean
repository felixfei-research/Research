import LifshitzStateLocation
open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators NNReal
namespace LifshitzEnergy

def spatialBox {d : ℕ} (lo hi : Fin d→ℝ) : Set (Fin d→ℝ) :=
  {z | ∀ i,z i∈Ioc (lo i) (hi i)}

noncomputable def spatialFilter {ι : Type*} {d : ℕ} (B : Finset ι) (mark : ι→Fin d→ℝ) (lo hi : Fin d→ℝ) :=
  @Finset.filter ι (fun p=>mark p∈spatialBox lo hi) (Classical.decPred _) B

noncomputable def markedTest {κ : Type*} {d : ℕ} (J : Finset κ)
    (a b : κ→ℝ) (lo hi : κ→Fin d→ℝ) (t : κ→ℝ) (x : ℝ) (z : Fin d→ℝ) : ℝ :=
  ∑ j∈J,((Ioc (a j) (b j)) ×ˢ spatialBox (lo j) (hi j)).indicator (fun _=>t j) (x,z)

lemma marked_test_measurable {κ : Type*} {d : ℕ} (J : Finset κ) (a b : κ→ℝ)
    (lo hi : κ→Fin d→ℝ) (t : κ→ℝ) :
    Measurable (fun p : ℝ×(Fin d→ℝ)=>markedTest J a b lo hi t p.1 p.2) := by
  have hm (j : κ) : MeasurableSet (spatialBox (lo j) (hi j)) := by
    have he : spatialBox (lo j) (hi j)=⋂ i : Fin d,(fun z=>z i) ⁻¹' Ioc (lo j i) (hi j i) := by
      ext z; simp [spatialBox]
    rw [he]
    exact MeasurableSet.iInter (fun i=>measurableSet_Ioc.preimage (measurable_pi_apply i))
  exact Finset.measurable_sum _ fun j _=>measurable_const.indicator (measurableSet_Ioc.prod (hm j))

lemma marked_test_nonnegative {κ : Type*} {d : ℕ} (J : Finset κ) (a b : κ→ℝ)
    (lo hi : κ→Fin d→ℝ) (t : κ→ℝ) (ht : ∀ j∈J,0≤t j) (x : ℝ) (z : Fin d→ℝ) :
    0≤markedTest J a b lo hi t x z := by
  unfold markedTest
  apply Finset.sum_nonneg
  intro j hj
  by_cases h : (x,z)∈(Ioc (a j) (b j)) ×ˢ spatialBox (lo j) (hi j)
  · rw [indicator_of_mem h]; exact ht j hj
  · rw [indicator_of_notMem h]

lemma marked_rare_identity {κ : Type*} {d : ℕ} (J : Finset κ) (a b : κ→ℝ)
    (lo hi : κ→Fin d→ℝ) (t : κ→ℝ)
    (hd : J.toSet.PairwiseDisjoint (fun j=>(Ioc (a j) (b j)) ×ˢ spatialBox (lo j) (hi j))) (x : ℝ) (z : Fin d→ℝ) :
    1-Real.exp (-markedTest J a b lo hi t x z)=markedTest J a b lo hi (fun j=>1-Real.exp (-t j)) x z := by
  classical
  by_cases h : ∃ j∈J,(x,z)∈(Ioc (a j) (b j)) ×ˢ spatialBox (lo j) (hi j)
  · obtain ⟨j,hj,hx⟩ := h
    have hpoint (c : κ→ℝ) : markedTest J a b lo hi c x z=c j := by
      unfold markedTest
      rw [Finset.sum_eq_single j]
      · exact indicator_of_mem hx _
      · intro i hi hij
        exact indicator_of_notMem (fun hiX=>Set.disjoint_left.mp (hd hi hj hij) hiX hx) _
      · exact fun h=>False.elim (h hj)
    rw [hpoint,hpoint]
  · have hpoint (c : κ→ℝ) : markedTest J a b lo hi c x z=0 :=
      Finset.sum_eq_zero fun i hi=>indicator_of_notMem (fun hx=>h ⟨i,hi,hx⟩) _
    rw [hpoint,hpoint]; simp

variable {Ω : Type*} [MeasurableSpace Ω]

lemma marked_rare_expectation {κ : Type*} {d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Finset κ) (a b : κ→ℝ) (lo hi : κ→Fin d→ℝ) (t : κ→ℝ)
    (hd : J.toSet.PairwiseDisjoint (fun j=>(Ioc (a j) (b j)) ×ˢ spatialBox (lo j) (hi j)))
    {X : Ω→ℝ} (hX : Measurable X) (z : Fin d→ℝ) :
    (∫ ω,1-Real.exp (-markedTest J a b lo hi t (X ω) z) ∂μ)=
      ∑ j∈J,(spatialBox (lo j) (hi j)).indicator
        (fun _=>(1-Real.exp (-t j))*intervalMass μ X (a j) (b j)) z := by
  classical
  simp_rw [marked_rare_identity J a b lo hi t hd,markedTest]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl (fun j hj=>?_ )
    by_cases h : z∈spatialBox (lo j) (hi j)
    · rw [indicator_of_mem h]
      have he : (fun x=>((Ioc (a j) (b j)) ×ˢ spatialBox (lo j) (hi j)).indicator
          (fun _=>1-Real.exp (-t j)) (X x,z)) =
          (X ⁻¹' Ioc (a j) (b j)).indicator (fun _=>1-Real.exp (-t j)) := by
        funext x
        simp [Set.indicator,mem_prod,h]
      rw [he,integral_indicator_const _ (measurableSet_Ioc.preimage hX),smul_eq_mul,mul_comm]
      rfl
    · rw [indicator_of_notMem h]
      simp [Set.indicator,mem_prod,h]
  · intro j _
    let Q := {x : Ω | X x∈Ioc (a j) (b j) ∧ z∈spatialBox (lo j) (hi j)}
    have hQ : MeasurableSet Q := (measurableSet_Ioc.preimage hX).inter
      (by change MeasurableSet {x : Ω | z∈spatialBox (lo j) (hi j)}
          by_cases h : z∈spatialBox (lo j) (hi j) <;> simp [h])
    exact (integrable_const _).indicator hQ

theorem actual_spatial_block_laplace {ι κ : Type*} {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℕ→Finset ι)
    (m : ℕ→ι→Ω→ℝ) (mark : ℕ→ι→Fin d→ℝ)
    (hm : ∀ n i,Measurable (m n i)) (hIndep : ∀ n,iIndepFun (m n) μ)
    (N : ℝ→ℝ) (hN : Monotone N) (V : ℕ→ℝ) (hV : ∀ n,0≤V n)
    (hQ : ∀ y>0,Tendsto (fun n=>unfolded N (V n) (physicalQuantile N (V n) y)) atTop (𝓝 y))
    (hMax : ∀ y>0, ∃ ε : ℕ→ℝ,Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,0≤ε n ∧ ∀ i∈B n,blockCutProb μ (m n i) (physicalQuantile N (V n) y)≤ε n)
    (J : Finset κ) (a b : κ→ℝ) (lo hi : κ→Fin d→ℝ) (t : κ→ℝ)
    (ha : ∀ j∈J,0<a j) (hab : ∀ j∈J,a j≤b j) (ht : ∀ j∈J,0≤t j)
    (hd : J.toSet.PairwiseDisjoint (fun j=>(Ioc (a j) (b j)) ×ˢ spatialBox (lo j) (hi j)))
    (vol : κ→ℝ) (hvol : ∀ j∈J,0≤vol j)
    (hInt : ∀ j∈J,∀ y>0,Tendsto
      (fun n=>∑ i∈spatialFilter (B n) (mark n) (lo j) (hi j),
        blockCutProb μ (m n i) (physicalQuantile N (V n) y)) atTop (𝓝 (y*vol j))) :
    Tendsto (fun n=>∫ ω,Real.exp (-(∑ i∈B n,
      markedTest J a b lo hi t (unfolded N (V n) (m n i ω)) (mark n i))) ∂μ) atTop
       (𝓝 (Real.exp (-(∑ j∈J,(1-Real.exp (-t j))*((b j-a j)*vol j))))) := by
  classical
  let U := fun n i ω=>unfolded N (V n) (m n i ω)
  let f := fun n i x=>markedTest J a b lo hi t x (mark n i)
  let p := fun n i=>∫ ω,1-Real.exp (-f n i (U n i ω)) ∂μ
  let F := fun j n=>spatialFilter (B n) (mark n) (lo j) (hi j)
  have Um (n : ℕ) (i : ι) : Measurable (U n i) := measurable_const.mul (hN.measurable.comp (hm n i))
  have fm n i : Measurable (f n i) :=
    (marked_test_measurable J a b lo hi t).comp (measurable_id.prodMk measurable_const)
  have fnon n i x : 0≤f n i x:=marked_test_nonnegative J a b lo hi t ht _ _
  let M := 1+∑ j∈J,|b j|
  have hM : 0<M := by dsimp [M]; positivity
  have hMb (j : κ) (hj : j∈J) : b j≤M := by
    have h := Finset.single_le_sum (f:=fun j=>|b j|) (fun _ _=>abs_nonneg _) hj
    dsimp [M]; linarith [le_abs_self (b j)]
  obtain ⟨η,hη,hηbound⟩ := hMax (M+1) (by positivity)
  have hp : ∀ᶠ n in atTop,0≤η n ∧ ∀ i∈B n,0≤p n i ∧ p n i≤η n := by
    filter_upwards [hηbound,(hQ (M+1) (by positivity)).eventually (lt_mem_nhds (by linarith : M<M+1))]
      with n hn hqn
    refine ⟨hn.1,fun i hi=>⟨integral_nonneg (fun ω=>sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (fnon n i _)))),?_⟩⟩
    let A := {ω : Ω | U n i ω≤M}
    have hA : MeasurableSet A := measurableSet_le (Um n i) measurable_const
    have hI : Integrable (fun ω=>1-Real.exp (-f n i (U n i ω))) μ :=
      Integrable.of_bound (measurable_const.sub
        (Real.continuous_exp.measurable.comp ((fm n i).comp (Um n i)).neg)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω=>by
          rw [Real.norm_eq_abs,abs_of_nonneg
            (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (fnon n i _))))]
          linarith [Real.exp_pos (-f n i (U n i ω))])
    have hpoint (ω : Ω) : 1-Real.exp (-f n i (U n i ω))≤A.indicator (fun _=>(1:ℝ)) ω := by
      by_cases hω : ω∈A
      · rw [indicator_of_mem hω]; linarith [Real.exp_pos (-f n i (U n i ω))]
      · rw [indicator_of_notMem hω]
        have hzero : f n i (U n i ω)=0 := Finset.sum_eq_zero fun j hj=>
          indicator_of_notMem (fun hx=>hω (hx.1.2.trans (hMb j hj))) _
        simp [hzero]
    have hCmp := integral_mono hI ((integrable_const _).indicator hA) hpoint
    rw [integral_indicator_const _ hA,smul_eq_mul,mul_one] at hCmp
    refine hCmp.trans ?_
    exact (measureReal_mono (s₁:=A)
      (s₂:={ω | m n i ω≤physicalQuantile N (V n) (M+1)}) (fun ω hω=>
        (unfolded_bracket hN (hV n) (lo:=m n i ω) (y:=M) hω hqn).2 hω)).trans (hn.2 i hi)
  have hMass (j : κ) (hj : j∈J) :
      Tendsto (fun n=>∑ i∈F j n,intervalMass μ (U n i) (a j) (b j)) atTop
        (𝓝 ((b j-a j)*vol j)) := by
    have C (y : ℝ) (hy : 0<y) := physical_block_intensity μ (F j) m N hN V hV
      (vol j) (hvol j hj) hQ (hInt j hj) hy
    have hd := (C _ ((ha j hj).trans_le (hab j hj))).sub (C _ (ha j hj))
    rw [←sub_mul] at hd
    refine hd.congr' (Eventually.of_forall fun n=>?_ )
    dsimp only
    rw [←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _=>(intervalMass_difference μ (Um n i) (hab j hj)).symm
  have hsum := tendsto_finset_sum J (fun j hj=>(hMass j hj).const_mul (1-Real.exp (-t j)))
  have hS : Tendsto (fun n=>∑ i∈B n,p n i) atTop
       (𝓝 (∑ j∈J,(1-Real.exp (-t j))*((b j-a j)*vol j))) := by
    refine hsum.congr' (Eventually.of_forall fun n=>?_ )
    dsimp only
    simp_rw [Finset.mul_sum]
    conv_lhs => arg 2; intro j; unfold F spatialFilter; rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _=>?_ 
    dsimp [p,f]
    rw [marked_rare_expectation μ J a b lo hi t hd (Um n i) (mark n i)]
    refine Finset.sum_congr rfl fun j _=>?_ 
    by_cases h : mark n i∈spatialBox (lo j) (hi j) <;> simp [h,Set.indicator]
  apply (rare_factors_poisson B p η hη hp hS).congr'
  refine Eventually.of_forall fun n=>?_ 
  have hInd : iIndepFun (fun i ω=>f n i (U n i ω)) μ :=
    ((hIndep n).comp (fun _=>unfolded N (V n)) (fun _=>measurable_const.mul hN.measurable)).comp _ (fm n)
  have h := finite_block_laplace_product (B n) (fun i ω=>f n i (U n i ω))
    (fun i=>(fm n i).comp (Um n i)) hInd (fun x=>max 0 x) (measurable_const.max measurable_id) (fun x=>le_max_left _ _)
  simpa only [max_eq_right (fnon n _ _)] using h.symm

end LifshitzEnergy
