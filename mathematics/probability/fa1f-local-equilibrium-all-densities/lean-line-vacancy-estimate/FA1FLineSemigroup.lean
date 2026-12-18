import FA1FLineCylinderLimit
import Mathlib.Topology.Sequences
open Filter
open scoped BigOperators Topology
noncomputable section
namespace FA1FLine
open FA1FFront (End clock_exponential_uniformized genericClockExpNorm)

lemma layoutPullback_norm_le (g : Layout→Layout) (hg : Continuous g) :
    ‖layoutPullback g hg‖≤1 := by
  apply (layoutPullback g hg).opNorm_le_bound (by norm_num)
  rw [show (1:ℝ)=1 from rfl]
  intro f
  rw [one_mul]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 (fun x=>f.norm_coe_le_norm (g x))

lemma maskedClockStep_norm_le {A : Type*} [Fintype A] [Nonempty A] (site : A→ℤ)
    {q : ℝ} (hq : 0≤q) (hQ : q≤1) (M : ℤ→Bool) : ‖maskedClockStep site q M‖≤1 := by
  unfold maskedClockStep
  apply (norm_sum_le (Finset.univ : Finset (A × Bool)) _).trans
  have HB (a : A × Bool) : ‖lineWeight q a •
      layoutPullback (maskedRefresh M (eventOf site a)) (maskedRefresh_continuous M (eventOf site a))‖
        ≤lineWeight q a := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (lineWeight_nonneg hq hQ a)]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (layoutPullback_norm_le _ _) (lineWeight_nonneg hq hQ a)
  exact (Finset.sum_le_sum (fun a _=>HB a)).trans_eq (lineWeight_sum A q)

lemma lineBoxOperator_norm (N : ℕ) {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) :
    ‖lineBoxOperator N q t‖≤1 := by
  letI : Nonempty (lineBox N) := ⟨⟨0,by simp [lineBox]⟩⟩
  let site := fun a : lineBox N=>a.val
  let M := fun _ : ℤ => true
  let c := t*(Fintype.card (lineBox N):ℝ)
  have hc : 0≤c := by positivity
  have E : maskedClockGenerator site q M=physicalSiteGenerator (lineBox N) q := by
    simpa [site,M] using maskedClockGenerator_filter (lineBox N) (lineBox_nonempty N) q M
  unfold lineBoxOperator
  rw [←E,maskedClockGenerator,smul_smul,clock_exponential_uniformized,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
  have H := genericClockExpNorm (c • maskedClockStep site q M)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc] at H
  have HC : c * ‖maskedClockStep site q M‖≤c := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (maskedClockStep_norm_le site hq hQ M) hc
  change Real.exp (-c)*‖NormedSpace.exp ℝ (c • maskedClockStep site q M)‖≤1
  exact (mul_le_mul_of_nonneg_left (H.trans (Real.exp_le_exp.mpr HC)) (Real.exp_nonneg _)).trans_eq
    (by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero])

def truncateLayout (N : ℕ) (x : Layout) : Layout := fun i=>if i∈lineBox N then x i else false

lemma truncateLayout_continuous (N : ℕ) : Continuous (truncateLayout N) := by
  apply continuous_pi
  intro i
  unfold truncateLayout
  split
  · exact continuous_apply i
  · exact continuous_const

def truncateLayoutObs (N : ℕ) (f : LayoutObs) : LayoutObs :=
  f.compContinuous ⟨truncateLayout N,truncateLayout_continuous N⟩

lemma truncateLayoutObs_depends (N : ℕ) (f : LayoutObs) : DependsOn (truncateLayoutObs N f) (lineBox N) := by
  intro x y h
  have E : truncateLayout N x=truncateLayout N y := by
    funext j
    unfold truncateLayout
    split
    · rename_i he
      exact h j he
    · rfl
  change f (truncateLayout N x)=f (truncateLayout N y)
  rw [E]

theorem truncateLayout_continuous_uniformly (f : LayoutObs) :
    TendstoUniformly (fun n=>f ∘ truncateLayout n) f atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  by_contra! H
  have Bad : ∀ n : ℕ, ∃ N≥n, ∃ x : Layout, ε≤dist (f x) (f (truncateLayout N x)) := by
    intro n
    have U : ∃ᶠ N : ℕ in atTop, ∃ x : Layout, ε≤dist (f x) (f (truncateLayout N x)) := by
      simpa only [Filter.Frequently,not_exists,not_le,Function.comp_apply] using H
    exact (frequently_atTop.mp U) n
  choose N HN x hx using Bad
  obtain ⟨v,_,φ,hφ,T⟩ := (isCompact_univ : IsCompact (Set.univ : Set Layout)).tendsto_subseq
    (fun n=>Set.mem_univ (x n))
  have T2 : Tendsto (fun k=>truncateLayout (N (φ k)) (x (φ k))) atTop (𝓝 v) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have E : ∀ᶠ k : ℕ in atTop, i∈lineBox (N (φ k)) := by
      filter_upwards [eventually_ge_atTop i.natAbs] with k hk
      have HH := lineBox_mono (hk.trans ((hφ.id_le k).trans (HN (φ k)))) (show i∈lineBox i.natAbs by
        simp only [lineBox,Finset.mem_Icc]; omega)
      exact HH
    have K := tendsto_pi_nhds.mp T i
    exact K.congr' (E.mono fun k hk=>by simp [truncateLayout,hk])
  have T3 : Tendsto (fun k=>dist (f (x (φ k))) (f (truncateLayout (N (φ k)) (x (φ k))))) atTop (𝓝 0) := by
    have A := f.continuous.continuousAt.tendsto.comp T
    have B := f.continuous.continuousAt.tendsto.comp T2
    simpa only [dist_self] using A.dist B
  have hε' := le_of_tendsto_of_tendsto' (f:=fun _ : ℕ=>ε) tendsto_const_nhds T3 (fun k=>hx (φ k))
  exact (not_le_of_gt he) hε'

lemma truncateLayoutObs_tendsto (f : LayoutObs) :
    Tendsto (fun N=>truncateLayoutObs N f) atTop (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [(Metric.tendstoUniformly_iff.mp (truncateLayout_continuous_uniformly f))
    (ε/2) (by positivity)] with N HN
  have R : dist (truncateLayoutObs N f) f≤ε/2 :=
    (BoundedContinuousFunction.dist_le (by positivity)).mpr (fun x=> by
      change dist (f (truncateLayout N x)) (f x)≤_
      rw [dist_comm]
      exact (HN x).le)
  linarith

theorem lineBox_cylinder_norm_cauchy {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : LayoutObs) (K : Finset ℤ) (hK : DependsOn f K) :
    CauchySeq (fun N=>lineBoxOperator N q t f) := by
  obtain ⟨B,HB⟩ := every_finite_sites_in_box K
  let b (d : ℕ) := t^d/(d.factorial:ℝ)
  have hs : Summable b := by
    have H := NormedSpace.expSeries_summable' (𝕂:=ℝ) t
    change Summable (fun k : ℕ=>(k.factorial:ℝ)⁻¹ • t^k) at H
    simpa only [b,smul_eq_mul,inv_mul_eq_div] using H
  have HS : Tendsto (fun d : ℕ=>(2*‖f‖)*(K.card:ℝ)*(2*b d)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hs.tendsto_atTop_zero.const_mul (2:ℝ)).const_mul ((2*‖f‖)*(K.card:ℝ))
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨d,hd⟩ := (HS.eventually_lt_const hε).exists
  refine ⟨B+d,fun n hn m hm=>?_⟩
  let M := max n m
  letI : Nonempty (lineBox M) := ⟨⟨0,by simp [lineBox]⟩⟩
  let e : (lineBox M : Finset ℤ) ↪ ℤ := Function.Embedding.subtype _
  have hB : dist (lineBoxOperator n q t f) (lineBoxOperator m q t f) ≤
      (2*‖f‖)*(K.card:ℝ)*(2*t^d/(d.factorial:ℝ)) := by
    apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
    intro x
    rw [Real.dist_eq,lineBoxOperator_on_larger_tape (m:=M) (le_max_left n m),
      lineBoxOperator_on_larger_tape (m:=M) (le_max_right n m)]
    exact clock_cylinder_test_difference e hq hQ ht x x (activeMask (lineBox n)) (activeMask (lineBox m)) f K hK d
      (fun j hj i hi hi'=>activeMasks_match_on_window hn hm (HB hj) i hi hi') (fun _ _ _ _ _=>rfl)
  exact hB.trans_lt (by simpa [b,mul_div_assoc] using hd)

lemma lineBox_contraction_dist (N : ℕ) {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f g : LayoutObs) : dist (lineBoxOperator N q t f) (lineBoxOperator N q t g)≤dist f g := by
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  exact ((lineBoxOperator N q t).le_opNorm _).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (lineBoxOperator_norm N hq hQ ht) (norm_nonneg _))

theorem lineBox_strong_limit {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (f : LayoutObs) :
    ∃ g : LayoutObs, Tendsto (fun N=>lineBoxOperator N q t f) atTop (𝓝 g) := by
  have HC : CauchySeq (fun N=>lineBoxOperator N q t f) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨K,hK⟩ := (Metric.tendsto_nhds.mp (truncateLayoutObs_tendsto f) (ε/4) (by positivity)).exists
    let g := truncateLayoutObs K f
    obtain ⟨N,HN⟩ := Metric.cauchySeq_iff.mp
      (lineBox_cylinder_norm_cauchy hq hQ ht g (lineBox K) (truncateLayoutObs_depends K f)) (ε/4) (by positivity)
    refine ⟨N,fun i hi j hj=>?_⟩
    have H0 := dist_triangle (lineBoxOperator i q t f) (lineBoxOperator i q t g) (lineBoxOperator j q t f)
    have H1 := dist_triangle (lineBoxOperator i q t g) (lineBoxOperator j q t g) (lineBoxOperator j q t f)
    have E0 := lineBox_contraction_dist i hq hQ ht f g
    rw [dist_comm f g] at E0
    have E1 := lineBox_contraction_dist j hq hQ ht g f
    exact lt_of_le_of_lt H0 (by linarith only [hK,H1,E0,E1,HN i hi j hj,he])
  exact cauchySeq_tendsto_of_complete HC

def lineLimit (q t : ℝ) (f : LayoutObs) : LayoutObs :=
  limUnder atTop (fun N=>lineBoxOperator N q t f)

theorem lineLimit_tendsto {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (f : LayoutObs) :
    Tendsto (fun N=>lineBoxOperator N q t f) atTop (𝓝 (lineLimit q t f)) := by
  obtain ⟨g,G⟩ := lineBox_strong_limit hq hQ ht f
  unfold lineLimit
  rwa [G.limUnder_eq]

lemma lineLimit_eq_actualLineCylinder {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : LayoutObs) (x : Layout) : lineLimit q t f x=actualLineCylinder q t f x := by
  exact (((BoundedContinuousFunction.continuous_eval_const (x:=x)).tendsto _).comp
    (lineLimit_tendsto hq hQ ht f)).limUnder_eq.symm

lemma lineBoxOperator_semigroup (N : ℕ) (q s t : ℝ) (f : LayoutObs) :
    lineBoxOperator N q (s+t) f=lineBoxOperator N q s (lineBoxOperator N q t f) := by
  unfold lineBoxOperator
  rw [add_smul,NormedSpace.exp_add_of_commute
    (((Commute.refl (physicalSiteGenerator (lineBox N) q)).smul_left s).smul_right t),
      ContinuousLinearMap.mul_apply]

theorem lineLimit_semigroup {q s t : ℝ} (hq : 0≤q) (hQ : q≤1) (hs : 0≤s) (ht : 0≤t) (f : LayoutObs) :
    lineLimit q (s+t) f=lineLimit q s (lineLimit q t f) := by
  apply tendsto_nhds_unique (lineLimit_tendsto hq hQ (add_nonneg hs ht) f)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp (lineLimit_tendsto hq hQ ht f) (ε/2) (by positivity),
    Metric.tendsto_nhds.mp (lineLimit_tendsto hq hQ hs (lineLimit q t f)) (ε/2) (by positivity)]
    with N HT HS
  rw [lineBoxOperator_semigroup]
  have H := dist_triangle (lineBoxOperator N q s (lineBoxOperator N q t f))
    (lineBoxOperator N q s (lineLimit q t f)) (lineLimit q s (lineLimit q t f))
  have W := lineBox_contraction_dist N hq hQ hs (lineBoxOperator N q t f) (lineLimit q t f)
  exact H.trans_lt (by linarith only [HT,HS,W])

#print axioms lineLimit_semigroup
end FA1FLine
