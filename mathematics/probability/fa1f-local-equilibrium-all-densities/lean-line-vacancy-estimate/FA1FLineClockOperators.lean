import FA1FLineActualClockBounds
import FA1FLineMaskedClock
import FA1FMarkedPoissonExp
open scoped BigOperators Topology
noncomputable section
namespace FA1FLine
open FA1FFront (End clock_exponential_uniformized)

abbrev LayoutObs := BoundedContinuousFunction Layout ℝ

instance layoutObs_nontrivial : Nontrivial LayoutObs :=
  ⟨⟨0,1,fun e=>zero_ne_one (congrArg (fun f : LayoutObs=>f (fun _=>false)) e)⟩⟩
instance layoutEndTopoRing : IsTopologicalRing (End LayoutObs) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing _ inferInstance

lemma refresh_continuous (a : Ring) : Continuous (refresh a) := by
  apply continuous_pi
  intro j
  by_cases E : j=a.1
  · subst j
    have C : Continuous (fun x : Layout=>(x (a.1-1),x (a.1+1),x a.1)) :=
      (continuous_apply _).prodMk ((continuous_apply _).prodMk (continuous_apply _))
    have H : Continuous (fun v : Bool × Bool × Bool => if v.1 || v.2.1 then a.2 else v.2.2) :=
      continuous_of_discreteTopology
    simpa [Function.comp_def,refresh] using H.comp C
  · have C : Continuous (fun x : Layout=>x j) := continuous_apply j
    simpa [refresh,E] using C

lemma maskedRefresh_continuous (M : ℤ→Bool) (a : Ring) :
    Continuous (maskedRefresh M a) := by
  unfold maskedRefresh
  split
  · exact refresh_continuous a
  · exact continuous_id

def layoutPullbackLinear (g : Layout→Layout) (hg : Continuous g) : LayoutObs →ₗ[ℝ] LayoutObs where
  toFun f := f.compContinuous ⟨g,hg⟩
  map_add' f k := by ext x; rfl
  map_smul' r f := by ext x; rfl

def layoutPullback (g : Layout→Layout) (hg : Continuous g) : End LayoutObs :=
  (layoutPullbackLinear g hg).mkContinuous 1 (fun f => by
    rw [one_mul]
    apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
    exact fun x=>f.norm_coe_le_norm (g x))

lemma layoutPullback_apply (g : Layout→Layout) (hg : Continuous g) (f : LayoutObs) (x : Layout) :
    layoutPullback g hg f x=f (g x) := rfl

variable {A : Type*} [Fintype A]

def maskedClockStep (site : A→ℤ) (q : ℝ) (M : ℤ→Bool) : End LayoutObs :=
  ∑ a : A × Bool, lineWeight q a • layoutPullback (maskedRefresh M (eventOf site a))
    (maskedRefresh_continuous M (eventOf site a))

def maskedClockGenerator (site : A→ℤ) (q : ℝ) (M : ℤ→Bool) : End LayoutObs :=
  (Fintype.card A:ℝ) • (maskedClockStep site q M - 1)

def physicalSiteGenerator (S : Finset ℤ) (q : ℝ) : End LayoutObs :=
  ∑ i ∈ S, (q • (layoutPullback (refresh (i,true)) (refresh_continuous (i,true)) - 1) +
    (1-q) • (layoutPullback (refresh (i,false)) (refresh_continuous (i,false)) - 1))

lemma maskedClockStep_apply (site : A→ℤ) (q : ℝ) (M : ℤ→Bool) (f : LayoutObs) (x : Layout) :
    maskedClockStep site q M f x =
      ∑ a : A × Bool, lineWeight q a * f (maskedRefresh M (eventOf site a) x) := by
  simp only [maskedClockStep,ContinuousLinearMap.sum_apply,BoundedContinuousFunction.sum_apply,
    ContinuousLinearMap.smul_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul,layoutPullback_apply]

lemma maskedClockStep_word (site : A→ℤ) (q : ℝ) (M : ℤ→Bool) (k : ℕ) (f : LayoutObs) (x : Layout) :
    ((maskedClockStep site q M)^k) f x =
      wordExpectation site q k (fun l=>f (runMasked M l x)) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,maskedClockStep_apply]
    simp only [wordExpectation,runMasked,ih]

theorem maskedClockExp_word (site : A→ℤ) (q t : ℝ) (M : ℤ→Bool) (f : LayoutObs) (x : Layout) :
    NormedSpace.exp ℝ (t • maskedClockGenerator site q M) f x =
      clockExpectation site q t (fun l=>f (runMasked M l x)) := by
  let c : ℝ := (Fintype.card A:ℝ)*t
  let P := maskedClockStep site q M
  let ev : End LayoutObs →L[ℝ] ℝ :=
    (BoundedContinuousFunction.evalCLM ℝ x).comp (ContinuousLinearMap.apply ℝ LayoutObs f)
  unfold maskedClockGenerator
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
  rw [HP,BoundedContinuousFunction.smul_apply,smul_eq_mul,maskedClockStep_word]
  unfold c
  ring

theorem maskedClockGenerator_filter (S : Finset ℤ) (hS : S.Nonempty) (q : ℝ) (M : ℤ→Bool) :
    maskedClockGenerator (fun i : S=>i.val) q M=physicalSiteGenerator (S.filter fun i=>M i) q := by
  classical
  letI : Nonempty S := ⟨⟨hS.choose,hS.choose_spec⟩⟩
  let m : ℝ := Fintype.card S
  have hm : m≠0 := by unfold m; exact_mod_cast (Fintype.card_pos (α:=S)).ne'
  ext f x
  have K : m * ((∑ a : S × Bool, lineWeight q a * f (maskedRefresh M (eventOf Subtype.val a) x))-f x) =
      ∑ a : S × Bool, (if a.2 then q else 1-q) * (f (maskedRefresh M (eventOf Subtype.val a) x)-f x) := by
    have H (a : S × Bool) : m*lineWeight q a=(if a.2 then q else 1-q) := by unfold lineWeight m; field_simp
    simp_rw [←H,mul_sub,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum,←Finset.sum_mul,lineWeight_sum,one_mul]
  simp only [maskedClockGenerator,physicalSiteGenerator,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,
    BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.add_apply,smul_eq_mul,layoutPullback_apply,
    maskedClockStep_apply]
  change m * (_-f x)=_
  rw [K,Fintype.sum_prod_type,Finset.sum_filter]
  simp only [Fintype.sum_bool,eventOf,if_true,Bool.false_eq_true,if_false]
  let F (i : ℤ) :=
    q*(f (maskedRefresh M (i,true) x)-f x)+(1-q)*(f (maskedRefresh M (i,false) x)-f x)
  change (∑ i : S,F i.val) = _
  rw [Finset.sum_coe_sort S F]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases H : M i
  · simp [F,maskedRefresh,H]
  · simp [F,maskedRefresh,H]

#print axioms maskedClockExp_word
#print axioms maskedClockGenerator_filter
end FA1FLine
