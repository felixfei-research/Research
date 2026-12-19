import LifshitzFaceBands
open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators NNReal
namespace LifshitzEnergy

variable {Ω : Type*} [MeasurableSpace Ω]

lemma finite_marked_sum_measurable {κ : Type*} {d : ℕ}
    (X : Ω→ℕ→ℝ) (Z : Ω→ℕ→Fin d→ℝ)
    (hX : ∀ i,Measurable (fun ω=>X ω i)) (hZ : ∀ i,Measurable (fun ω=>Z ω i))
    (hfin : ∀ ω y,{j | X ω j≤y}.Finite)
    (J : Finset κ) (a b : κ→ℝ) (lo hi : κ→Fin d→ℝ) (t : κ→ℝ) :
    Measurable (fun ω=>∑' j,markedTest J a b lo hi t (X ω j) (Z ω j)) := by
  classical
  apply measurable_of_tendsto_metrizable
    (f:=fun n ω=>∑ i∈Finset.range n,markedTest J a b lo hi t (X ω i) (Z ω i))
  · exact fun n=>Finset.measurable_sum _ fun i _=>(marked_test_measurable J a b lo hi t).comp ((hX i).prodMk (hZ i))
  · apply tendsto_pi_nhds.mpr
    intro ω
    let y := 1+∑ j∈J,|b j|
    have hb (j : κ) (hj : j∈J) : b j≤y := by
      have hh := Finset.single_le_sum (f:=fun j=>|b j|) (fun _ _=>abs_nonneg _) hj
      dsimp [y]; linarith [le_abs_self (b j)]
    let T := (hfin ω y).toFinset
    have hz (i : ℕ) (hi' : i∉T) : markedTest J a b lo hi t (X ω i) (Z ω i)=0 := by
      have hp : y<X ω i := lt_of_not_ge (fun hh=>hi' ((hfin ω y).mem_toFinset.mpr hh))
      exact zero_marked_above_all _ _ _ _ _ _ _ (fun j hj=>(hb j hj).trans_lt hp)
    have hs : Summable (fun i=>markedTest J a b lo hi t (X ω i) (Z ω i)) :=
      summable_of_ne_finset_zero (s:=T) hz
    exact hs.hasSum.tendsto_sum_nat

lemma physical_energy_boundary_expectation {ι κ : Type*} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℕ→Finset ι) (X : ℕ→ι→Ω→ℝ) (hX : ∀ n i,Measurable (X n i))
    (hInt : ∀ x>0,Tendsto (fun n=>∑ p∈B n,μ.real {ω | X n p ω≤x}) atTop (𝓝 x))
    (J : Finset κ) (a b : κ→ℝ) {eps : ℝ} (heps : 0<eps)
    (ha : ∀ j∈J,eps<a j) (hb : ∀ j∈J,eps<b j) :
    ∀ ζ>0,∀ᶠ n in atTop,μ.real (boundaryStripEvent (B n) (X n) J a b eps)
      ≤4*eps*(J.card:ℝ)+ζ := by
  have hI (x : ℝ) (hx : eps<x) :
      Tendsto (fun n=>∑ i∈B n,intervalMass μ (X n i) (x-eps) (x+eps)) atTop (𝓝 (2*eps)) := by
    have h := (hInt (x+eps) (by linarith)).sub (hInt (x-eps) (by linarith))
    rw [show x+eps-(x-eps)=2*eps by ring] at h
    refine h.congr' (Eventually.of_forall fun n=>?_ )
    dsimp only
    rw [←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _=>(intervalMass_difference μ (hX n i) (by linarith)).symm
  let W := fun n=>∑ j∈J,((∑ p∈B n,intervalMass μ (X n p) (a j-eps) (a j+eps))+
        (∑ p∈B n,intervalMass μ (X n p) (b j-eps) (b j+eps)))
  have hW : Tendsto W atTop (𝓝 (4*eps*(J.card:ℝ))) := by
    have h := tendsto_finset_sum J (fun j hj=>(hI (a j) (ha j hj)).add (hI (b j) (hb j hj)))
    have he : (∑ _j∈J,(2*eps+2*eps))=4*eps*(J.card:ℝ) := by
      rw [Finset.sum_const,nsmul_eq_mul]; ring
    simpa only [he] using h
  intro ζ hζ
  filter_upwards [hW.eventually (gt_mem_nhds (by linarith : 4*eps*(J.card:ℝ)<4*eps*(J.card:ℝ)+ζ))] with n hn
  exact (boundary_strip_prob_le μ (B n) (X n) J a b eps).trans hn.le

set_option maxHeartbeats 850000 in
theorem original_spatial_laplace_transfer {ι κ : Type*} {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℕ→Finset ι)
    (m : ℕ→ι→Ω→ℝ) (shifted E : ℕ→Ω→ℕ→ℝ)
    (src : ℕ→Ω→ℕ→ι) (G : ℕ→Set Ω)
    (hG : ∀ n,MeasurableSet (G n))
    (hGprob : Tendsto (fun n=>μ.real (G n)ᶜ) atTop (𝓝 0))
    (F₁ F₂ η σ δ : ℕ→ℝ)
    (hGood : ∀ n,∀ ω∈G n, GoodOrderedSpectrum (B n) (fun p=>m n p ω)
      (shifted n ω) (E n ω) (F₁ n) (F₂ n) (η n) (σ n) (src n ω))
    (N : ℝ→ℝ) (V : ℕ→ℝ) (hN : Monotone N) (hV : ∀ n,0≤V n)
    (hC : Tendsto (fun n=>unfolded N (V n) (F₁ n)) atTop atTop)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hMod : ∀ n,∀ e≤F₁ n,V n*(N (e+2*σ n)-N (e-2*σ n))≤δ n)
    (hm : ∀ n p,Measurable (m n p)) (hE : ∀ n j,Measurable (fun ω=>E n ω j))
    (hLocal : ∀ n ω y,{j | unfolded N (V n) (E n ω j)≤y}.Finite)
    (hInt : ∀ x>0,Tendsto (fun n=>∑ p∈B n,blockUnfoldProb μ N (V n) x (m n p))
      atTop (𝓝 x))
    (hQ : ∀ x>0,Tendsto (fun n=>unfolded N (V n) (physicalQuantile N (V n) x)) atTop (𝓝 x))
    (centre : ℕ→ι→Fin d→ℝ) (Z : ℕ→Ω→ℕ→Fin d→ℝ)
    (hmZ : ∀ n j,Measurable (fun ω=>Z n ω j))
    (hMarks : ∀ᶠ n in atTop,∀ ω∈G n,∀ j,shifted n ω j≤F₁ n→∀ i,
      |Z n ω j i-centre n (src n ω j) i|≤δ n)
    (hMesh : PhysicalFaceCalibration μ B m centre N V)
    (J : Finset κ) (a b : κ→ℝ) (lo hi : κ→Fin d→ℝ) (t : κ→ℝ)
    (ha : ∀ j∈J,0<a j) (hab : ∀ j∈J,a j≤b j) (ht : ∀ j∈J,0≤t j) :
    Tendsto (fun n=> |(∫ ω,Real.exp (-(∑' j,
      markedTest J a b lo hi t (unfolded N (V n) (E n ω j)) (Z n ω j))) ∂μ)-
      (∫ ω,Real.exp (-(∑ p∈B n,
        markedTest J a b lo hi t (unfolded N (V n) (m n p ω)) (centre n p))) ∂μ)|)
      atTop (𝓝 0) := by
  classical
  let X := fun n p ω=>unfolded N (V n) (m n p ω)
  let Y := fun n ω j=>unfolded N (V n) (E n ω j)
  let f := markedTest J a b lo hi t
  have hU n : Measurable (unfolded N (V n)) := measurable_const.mul hN.measurable
  have hXm n i : Measurable (X n i) := (hU n).comp (hm n i)
  have hYm n j : Measurable (fun ω=>Y n ω j) := (hU n).comp (hE n j)
  let u := fun n ω=>Real.exp (-(∑' j,f (Y n ω j) (Z n ω j)))
  let v := fun n ω=>Real.exp (-(∑ i∈B n,f (X n i ω) (centre n i)))
  have hum n : Measurable (u n) := Real.continuous_exp.measurable.comp
    (finite_marked_sum_measurable (Y n) (Z n) (hYm n) (hmZ n) (hLocal n) J a b lo hi t).neg
  have hvm n : Measurable (v n) := Real.continuous_exp.measurable.comp
    (Finset.measurable_sum _ (fun i _=>(marked_test_measurable J a b lo hi t).comp ((hXm n i).prodMk measurable_const))).neg
  have hue n ω : u n ω∈Icc (0:ℝ) 1 := ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (tsum_nonneg (fun _=>marked_test_nonnegative J a b lo hi t ht _ _)))⟩
  have hve n ω : v n ω∈Icc (0:ℝ) 1 := ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Finset.sum_nonneg (fun _ _=>marked_test_nonnegative J a b lo hi t ht _ _)))⟩
  let U := fun n=> |(∫ ω,u n ω ∂μ)-(∫ ω,v n ω ∂μ)|
  change Tendsto U atTop (𝓝 0)
  refine Metric.tendsto_nhds.mpr (fun e he=>?_ )
  let Q := 1+∑ j∈J,|b j|
  have hq0 : 0≤Q := by dsimp [Q]; positivity
  have hQb (j : κ) (hj : j∈J) : b j≤Q := by
    have hh := Finset.single_le_sum (f:=fun j=>|b j|) (fun _ _=>abs_nonneg _) hj
    dsimp [Q]; linarith [le_abs_self (b j)]
  have hmin (J : Finset κ) : (∀ j∈J,0<a j) → ∃ c>0, ∀ j∈J,c≤a j := by
    induction J using Finset.induction_on with
    | empty => intro _; exact ⟨1,by norm_num,by simp⟩
    | insert i J hi ih =>
      intro hp
      obtain ⟨c,hc,hj⟩ := ih (fun j hj=>hp j (Finset.mem_insert_of_mem hj))
      refine ⟨min c (a i),lt_min hc (hp i (Finset.mem_insert_self _ _)),?_⟩
      intro j hj'
      rcases Finset.mem_insert.mp hj' with rfl|hj'
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hj j hj')
  obtain ⟨c,hc,hcj⟩ := hmin J ha
  let F := ((faceList (d:=d) J).card:ℝ)
  have hF : 0≤F := Nat.cast_nonneg _
  let D := 4*(J.card:ℝ)+2*F*(Q+1)
  have hD : 0≤D := by dsimp [D]; positivity
  let eps := min (1/2) (min (c/2) (e/(16*(D+1))))
  have heps : 0<eps := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have heps1 : eps<1 := (min_le_left _ _).trans_lt (by norm_num)
  have hcut (j : κ) (hj : j∈J) : eps<a j := by
    have hh : eps≤c/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hcj j hj]
  let s := e/(16*(F+1))
  have hs : 0<s := by dsimp [s]; positivity
  have hde : eps*D≤e/16 := by
    have hb : eps≤e/(16*(D+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hh := (le_div_iff₀ (show 0<16*(D+1) by positivity)).mp hb
    nlinarith only [hh,heps]
  have hsF : F*s≤e/16 := by
    have heq : s*(16*(F+1))=e := by dsimp [s]; field_simp
    nlinarith only [heq,hs]
  have hpEnergy := physical_energy_boundary_expectation μ B X hXm hInt J a b heps hcut
    (fun j hj=>(hcut j hj).trans_le (hab j hj)) (e/8) (by positivity)
  have hpFace := spatial_boundary_strips_small μ B m centre N V hN hV hQ hMesh J lo hi hq0 heps heps1 hs
  filter_upwards [hpEnergy,hpFace,hGprob.eventually (gt_mem_nhds (by positivity : 0<e/4)),
    hC.eventually_gt_atTop Q,hδ.eventually (gt_mem_nhds heps),hMarks] with n heN hfN hGn hcn hδn hmark
  let EB := boundaryStripEvent (B n) (X n) J a b eps
  let SB := spatialFaceEvent (B n) (X n) (centre n) J lo hi Q eps
  let bad := (G n)ᶜ ∪ (EB ∪ SB)
  have hbad : MeasurableSet bad := (hG n).compl.union
    ((boundary_strip_measurable _ (hXm n) _ _ _ _).union
      (spatial_face_event_measurable _ (hXm n) _ _ _ _ _ _))
  have hag (ω : Ω) (hω : ω∉bad) : u n ω=v n ω := by
    have hGoodω : ω∈G n := by
      by_contra h; exact hω (Or.inl h)
    have hstrip : ω∉EB := fun h=>hω (Or.inr (Or.inl h))
    have hface : ω∉SB := fun h=>hω (Or.inr (Or.inr h))
    have hEq := actual_ordered_marked_tests (hGood n ω hGoodω) hN (hV n) hδn (hMod n)
      (Z n ω) (centre n) (hmark ω hGoodω) J a b lo hi t (fun j hj=>(hQb j hj).trans_lt hcn)
      Q hQb (fun p hp j hj=>no_boundary_strip hstrip hp hj)
      (fun p hp hpQ j hj=>no_spatial_faces hface hp hpQ hj)
    exact congrArg (fun x=>Real.exp (-x)) hEq
  have hdiff := bounded_expectation_agreement (μ:=μ) (hum n) (hvm n) (hue n) (hve n) hbad hag
  have hB := (measureReal_union_le (μ:=μ) (G n)ᶜ (EB ∪ SB)).trans
    (add_le_add_left (measureReal_union_le EB SB) _)
  have hTot : μ.real bad<e := by
    have hComb : 4*eps*(J.card:ℝ)+F*(2*eps*(Q+1)+s)=eps*D+F*s := by dsimp [D]; ring
    have hE : μ.real EB≤4*eps*(J.card:ℝ)+e/8 := heN
    have hF' : μ.real SB≤F*(2*eps*(Q+1)+s) := hfN
    linarith only [hB,hE,hF',hGn,hComb,hde,hsF,he]
  rw [Real.dist_eq,sub_zero,abs_abs]
  exact hdiff.trans_lt hTot

end LifshitzEnergy
