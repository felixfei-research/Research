import FA1FRingActual
open scoped BigOperators Topology
noncomputable section
namespace FA1FLine
open FA1FFront (End clock_exponential_uniformized)

lemma cyclicChartRefresh_continuous (m l : ℤ) (a : Ring) :
    Continuous (cyclicChartRefresh m l a) := by
  apply continuous_pi
  intro j
  by_cases E : l≤a.1 ∧ a.1<l+m ∧ (j-l)%m=(a.1-l)%m
  · have C : Continuous (fun x : Layout=>(x (j-1),x (j+1),x j)) :=
      (continuous_apply _).prodMk ((continuous_apply _).prodMk (continuous_apply _))
    have H : Continuous (fun v : Bool × Bool × Bool => if v.1 || v.2.1 then a.2 else v.2.2) :=
      continuous_of_discreteTopology
    simpa [Function.comp_def,cyclicChartRefresh,E] using H.comp C
  · simpa [cyclicChartRefresh,E] using (continuous_apply j : Continuous (fun x : Layout=>x j))

variable {A : Type*} [Fintype A]
def cyclicClockStep (site : A→ℤ) (q : ℝ) (m l : ℤ) : End LayoutObs :=
  ∑ a : A × Bool, lineWeight q a • layoutPullback (cyclicChartRefresh m l (eventOf site a))
    (cyclicChartRefresh_continuous m l (eventOf site a))

def cyclicClockGenerator (site : A→ℤ) (q : ℝ) (m l : ℤ) : End LayoutObs :=
  (Fintype.card A:ℝ) • (cyclicClockStep site q m l - 1)

lemma cyclicClockStep_apply (site : A→ℤ) (q : ℝ) (m l : ℤ) (f : LayoutObs) (x : Layout) :
    cyclicClockStep site q m l f x =
      ∑ a : A × Bool, lineWeight q a * f (cyclicChartRefresh m l (eventOf site a) x) := by
  simp only [cyclicClockStep,ContinuousLinearMap.sum_apply,BoundedContinuousFunction.sum_apply,
    ContinuousLinearMap.smul_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul,layoutPullback_apply]

lemma cyclicClockStep_word (site : A→ℤ) (q : ℝ) (m l : ℤ) (k : ℕ) (f : LayoutObs) (x : Layout) :
    ((cyclicClockStep site q m l)^k) f x =
      wordExpectation site q k (fun tape=>f (runCyclicChart m l tape x)) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,cyclicClockStep_apply]
    simp only [wordExpectation,runCyclicChart,ih]

theorem cyclicClockExp_word (site : A→ℤ) (q t : ℝ) (m l : ℤ) (f : LayoutObs) (x : Layout) :
    NormedSpace.exp ℝ (t • cyclicClockGenerator site q m l) f x =
      clockExpectation site q t (fun tape=>f (runCyclicChart m l tape x)) := by
  let c : ℝ := (Fintype.card A:ℝ)*t
  let P := cyclicClockStep site q m l
  let ev : End LayoutObs →L[ℝ] ℝ :=
    (BoundedContinuousFunction.evalCLM ℝ x).comp (ContinuousLinearMap.apply ℝ LayoutObs f)
  unfold cyclicClockGenerator
  rw [smul_smul,mul_comm t,clock_exponential_uniformized]
  change Real.exp (-c)*ev (NormedSpace.exp ℝ (c • P))=_
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=End LayoutObs)),
    ev.map_tsum (NormedSpace.expSeries_summable' (𝕂:=ℝ) (c • P))]
  congr 1
  apply tsum_congr
  intro k
  have HP (k : ℕ) (g : LayoutObs) : ((c • P)^k) g = c^k • (P^k) g := by
    induction k with
    | zero => simp
    | succ k IH =>
      rw [pow_succ',pow_succ' P,pow_succ' c,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
        IH,ContinuousLinearMap.smul_apply,map_smul,smul_smul]
  change (k.factorial:ℝ)⁻¹ * (((c • P)^k) f x)=_
  rw [HP,BoundedContinuousFunction.smul_apply,smul_eq_mul,cyclicClockStep_word]
  unfold c
  ring


lemma cyclicClockGenerator_sum (S : Finset ℤ) (hS : S.Nonempty) (q : ℝ) (m l : ℤ) :
    cyclicClockGenerator (fun i : S=>i.val) q m l =
      ∑ i ∈ S, (q • (layoutPullback (cyclicChartRefresh m l (i,true))
        (cyclicChartRefresh_continuous m l (i,true)) - 1) +
        (1-q) • (layoutPullback (cyclicChartRefresh m l (i,false))
        (cyclicChartRefresh_continuous m l (i,false)) - 1)) := by
  classical
  letI : Nonempty S := ⟨⟨hS.choose,hS.choose_spec⟩⟩
  let v : ℝ := Fintype.card S
  have hv : v≠0 := by unfold v; exact_mod_cast (Fintype.card_pos (α:=S)).ne'
  ext f x
  have K : v * ((∑ a : S × Bool, lineWeight q a * f (cyclicChartRefresh m l (eventOf Subtype.val a) x))-f x) =
      ∑ a : S × Bool, (if a.2 then q else 1-q) * (f (cyclicChartRefresh m l (eventOf Subtype.val a) x)-f x) := by
    have H (a : S × Bool) : v*lineWeight q a=(if a.2 then q else 1-q) := by unfold lineWeight v; field_simp
    simp_rw [←H,mul_sub,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum,←Finset.sum_mul,lineWeight_sum,one_mul]
  simp only [cyclicClockGenerator,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,
    BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.add_apply,smul_eq_mul,layoutPullback_apply,
    cyclicClockStep_apply]
  change v * (_-f x)=_
  rw [K,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,eventOf,if_true,Bool.false_eq_true,if_false]
  exact Finset.sum_coe_sort S (fun i=>q*(f (cyclicChartRefresh m l (i,true) x)-f x)+
    (1-q)*(f (cyclicChartRefresh m l (i,false) x)-f x))

lemma cyclicSites_nonempty {m l : ℤ} (hm : 0<m) : (cyclicSites m l).Nonempty :=
  ⟨l,mem_cyclicSites.mpr ⟨le_rfl,by omega⟩⟩

theorem actual_ring_poisson_padding_exact {m l : ℤ} (hm : 0<m) (S : Finset ℤ)
    (H : cyclicSites m l⊆S) (q t : ℝ) (f : LayoutObs) (x : Layout) :
    clockExpectation (fun i : S=>i.val) q t (fun tape=>f (runCyclicChart m l tape x)) =
      clockExpectation (fun i : cyclicSites m l=>i.val) q t (fun tape=>f (runCyclicChart m l tape x)) := by
  have equalGenerators :
      cyclicClockGenerator (fun i : S=>i.val) q m l =
        cyclicClockGenerator (fun i : cyclicSites m l=>i.val) q m l := by
    rw [cyclicClockGenerator_sum S ((cyclicSites_nonempty hm).mono H),
      cyclicClockGenerator_sum _ (cyclicSites_nonempty hm)]
    symm
    refine Finset.sum_subset H ?_
    intro i hi hn
    have Hnot : ¬(l ≤ i ∧ i < l+m) := hn ∘ mem_cyclicSites.mpr
    have id (b : Bool) : cyclicChartRefresh m l (i,b) = id := by
      funext y j
      simp only [cyclicChartRefresh]
      exact if_neg (fun h=>Hnot ⟨h.1,h.2.1⟩)
    have z (b : Bool) : layoutPullback (cyclicChartRefresh m l (i,b))
        (cyclicChartRefresh_continuous m l (i,b)) = 1 := by
      ext f y
      exact congrArg f (congrFun (id b) y)
    simp only [z,sub_self,smul_zero,add_zero]
  rw [←cyclicClockExp_word,←cyclicClockExp_word,equalGenerators]

#print axioms actual_ring_poisson_padding_exact
end FA1FLine
