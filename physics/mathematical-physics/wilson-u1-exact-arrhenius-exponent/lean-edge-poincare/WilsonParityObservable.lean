import WilsonEdgePoincare
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
namespace WilsonUpper
open Set Filter MeasureTheory WilsonTorus
open scoped BigOperators Topology

def principalAngle (θ : CircleAngle) : ℝ :=
  (AddCircle.equivIoc (2*Real.pi) (-Real.pi) θ : ℝ)

theorem principalAngle_mem (θ : CircleAngle) : principalAngle θ ∈ Ioc (-Real.pi) Real.pi := by
  have he : -Real.pi + 2*Real.pi = Real.pi := by ring
  unfold principalAngle
  have H := (AddCircle.equivIoc (2*Real.pi) (-Real.pi) θ).property
  exact ⟨H.1, H.2.trans he.le⟩

theorem principalAngle_coe (θ : CircleAngle) : (principalAngle θ : CircleAngle) = θ :=
  (AddCircle.equivIoc (2*Real.pi) (-Real.pi)).symm_apply_apply θ

theorem principalAngle_of_rep (x : ℝ) (hx : x ∈ Ioc (-Real.pi) Real.pi) :
    principalAngle (x : CircleAngle) = x := by
  have he : -Real.pi + 2*Real.pi = Real.pi := by ring
  have H : (AddCircle.equivIoc (2*Real.pi) (-Real.pi)) (x : CircleAngle) =
      ⟨x, by rwa [he]⟩ := by
    rw [Equiv.apply_eq_iff_eq_symm_apply]
    rfl
  exact congrArg Subtype.val H

def cutoff (d : ℝ) (hd : 0<d) (hp : 2*d<Real.pi) : ContDiffBump (0:ℝ) :=
  ⟨Real.pi-2*d, Real.pi-d, sub_pos.mpr hp, by linarith⟩

def parityObservable (n : ℕ) (d : ℝ) (hd : 0<d) (hp : 2*d<Real.pi)
    (a : Edge n → CircleAngle) : ℝ :=
  (∏ p : Vertex n, cutoff d hd hp (principalAngle (edgeCurl a p))) *
    Real.cos ((∑ p : Vertex n, principalAngle (edgeCurl a p))/2)

theorem parityObservable_gauge (n : ℕ) (d : ℝ) (hd : 0<d) (hp : 2*d<Real.pi) :
    GaugeInvariant (parityObservable n d hd hp) := by
  intro a φ
  have C (p : Vertex n) : edgeCurl (a+gaugeEdges φ) p = edgeCurl a p := by
    rcases p with ⟨x,y⟩
    unfold edgeCurl horizontal vertical
    simp only [Pi.add_apply,gaugeEdges]
    abel
  simp only [parityObservable,C]

theorem parityObservable_sheet (n : ℕ) (d : ℝ) (hd : 0<d) (hp : 2*d<Real.pi)
    (a : Edge n → CircleAngle)
    (hinside : ∀ p, |principalAngle (edgeCurl a p)| ≤ Real.pi-2*d)
    (q : ℤ) (hq : (∑ p : Vertex n, principalAngle (edgeCurl a p)) = q*(2*Real.pi)) :
    parityObservable n d hd hp a = (-1 : ℝ)^q := by
  have H (p : Vertex n) : cutoff d hd hp (principalAngle (edgeCurl a p)) = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    simpa [Metric.mem_closedBall,cutoff,Real.dist_eq] using hinside p
  simp only [parityObservable,H,Finset.prod_const_one,one_mul,hq]
  rw [show ((q:ℝ)*(2*Real.pi))/2 = (q:ℝ)*Real.pi by ring]
  simpa using Real.cos_add_int_mul_pi 0 q

#print axioms parityObservable_gauge
#print axioms parityObservable_sheet
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open Set Filter MeasureTheory WilsonTorus
open scoped BigOperators Topology

theorem principalAngle_locally_affine (x : ℝ)
    (h : principalAngle (x : CircleAngle) < Real.pi) :
    (fun y : ℝ => principalAngle (y : CircleAngle)) =ᶠ[𝓝 x]
      fun y => principalAngle (x : CircleAngle) + (y-x) := by
  let u := principalAngle (x : CircleAngle)
  have hu : u ∈ Ioo (-Real.pi) Real.pi := ⟨(principalAngle_mem _).1,h⟩
  have hc : Continuous (fun y : ℝ => u+(y-x)) := by fun_prop
  have H : ∀ᶠ y in 𝓝 x, u+(y-x) ∈ Ioo (-Real.pi) Real.pi := by
    apply hc.continuousAt
    apply IsOpen.mem_nhds isOpen_Ioo
    simpa using hu
  filter_upwards [H] with y hy
  have E : (u + (y-x) : ℝ) = u+(y-x) := rfl
  have F : ((u+(y-x) : ℝ) : CircleAngle) = (y : CircleAngle) := by
    rw [AddCircle.coe_add,AddCircle.coe_sub,show (u : CircleAngle) = (x : CircleAngle) from principalAngle_coe _]
    abel
  rw [← F,principalAngle_of_rep _ (Ioo_subset_Ioc_self hy)]

theorem cutoff_vanishes_near_cut (d : ℝ) (hd : 0<d) (hp : 2*d<Real.pi)
    {x : ℝ} (hx : principalAngle (x : CircleAngle) = Real.pi) :
    (fun y : ℝ => cutoff d hd hp (principalAngle (y : CircleAngle))) =ᶠ[𝓝 x]
      fun _ => 0 := by
  have ha : 0 ≤ Real.pi-d := by linarith
  have hb : Real.pi-d < Real.pi := by linarith
  have H : Real.cos x < Real.cos (Real.pi-d) := by
    rw [← circleCos_coe, ← principalAngle_coe (x : CircleAngle),hx,circleCos_coe]
    exact Real.strictAntiOn_cos ⟨ha,hb.le⟩ ⟨Real.pi_pos.le,le_rfl⟩ hb
  have hc : ∀ᶠ y in 𝓝 x, Real.cos y < Real.cos (Real.pi-d) := by
    exact Real.continuous_cos.continuousAt.eventually_lt continuousAt_const H
  filter_upwards [hc] with y hy
  set u := principalAngle (y : CircleAngle)
  have hu : |u| ≤ Real.pi := abs_le.mpr ⟨(principalAngle_mem _).1.le,(principalAngle_mem _).2⟩
  have HY : Real.cos |u| < Real.cos (Real.pi-d) := by
    rw [Real.cos_abs,← circleCos_coe,show (u : CircleAngle) = (y : CircleAngle) from principalAngle_coe _,circleCos_coe]
    exact hy
  have hyR : Real.pi-d ≤ |u| := by
    by_contra! Z
    exact (not_lt_of_ge
      (Real.strictAntiOn_cos ⟨abs_nonneg _,hu⟩ ⟨ha,hb.le⟩ Z).le) HY
  apply ContDiffBump.zero_of_le_dist
  simpa [cutoff,Real.dist_eq] using hyR

#print axioms principalAngle_locally_affine
#print axioms cutoff_vanishes_near_cut
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open Set Filter MeasureTheory WilsonTorus
open scoped BigOperators Topology

def curlLine {n : ℕ} (p : Vertex n) : (Edge n → ℝ) →L[ℝ] ℝ :=
  let P (j : Edge n) : (Edge n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  P (false,(p.1,p.2)) + P (true,(succFin p.1,p.2)) -
  P (false,(p.1,succFin p.2)) - P (true,(p.1,p.2))

theorem curlLine_apply {n : ℕ} (p : Vertex n) (a : Edge n → ℝ) :
    curlLine p a = edgeCurl a p := rfl

theorem curlLine_sum_zero {n : ℕ} (a : Edge n → ℝ) :
    ∑ p : Vertex n, curlLine p a = 0 := by simp only [curlLine_apply,sum_edgeCurl_zero]

theorem curlLine_circle {n : ℕ} (p : Vertex n) (a : Edge n → ℝ) :
    (curlLine p a : CircleAngle) = edgeCurl (circleEdges a) p := rfl

def angleLocal {n : ℕ} (a : Edge n → ℝ) (p : Vertex n) (v : Edge n → ℝ) :=
  principalAngle (edgeCurl (circleEdges a) p) + (curlLine p v - curlLine p a)

theorem principalEdgeAngle_locally_affine {n : ℕ} (a : Edge n → ℝ) (p : Vertex n)
    (hp : principalAngle (edgeCurl (circleEdges a) p) < Real.pi) :
    (fun v : Edge n → ℝ => principalAngle (edgeCurl (circleEdges v) p)) =ᶠ[𝓝 a]
      angleLocal a p := by
  have H := principalAngle_locally_affine (curlLine p a) (by rwa [curlLine_circle])
  have T : Tendsto (curlLine p) (𝓝 a) (𝓝 (curlLine p a)) :=
    (curlLine p).continuous.continuousAt
  simpa only [angleLocal,curlLine_circle] using T.eventually H

theorem parityObservable_locally_zero {n : ℕ} (d : ℝ) (hd : 0<d) (hp : 2*d<Real.pi)
    (a : Edge n → ℝ) (p : Vertex n)
    (hCut : principalAngle (edgeCurl (circleEdges a) p) = Real.pi) :
    edgeFn (parityObservable n d hd hp) =ᶠ[𝓝 a] fun _ => 0 := by
  have H := cutoff_vanishes_near_cut d hd hp
    (x := curlLine p a) (by rwa [curlLine_circle])
  have T : Tendsto (curlLine p) (𝓝 a) (𝓝 (curlLine p a)) :=
    (curlLine p).continuous.continuousAt
  have Ha := T.eventually H
  filter_upwards [Ha] with v hv
  simp only [edgeFn,Function.comp_apply,parityObservable]
  rw [Finset.prod_eq_zero (Finset.mem_univ p) (by simpa only [curlLine_circle] using hv),zero_mul]

theorem parityObservable_locally_product {n : ℕ} (d : ℝ) (hd : 0<d) (hp : 2*d<Real.pi)
    (a : Edge n → ℝ)
    (hNoCut : ∀ p, principalAngle (edgeCurl (circleEdges a) p) < Real.pi) :
    edgeFn (parityObservable n d hd hp) =ᶠ[𝓝 a]
      fun v => (∏ p : Vertex n, cutoff d hd hp (angleLocal a p v)) *
        Real.cos ((∑ p : Vertex n, principalAngle (edgeCurl (circleEdges a) p))/2) := by
  have H : ∀ᶠ v in 𝓝 a, ∀ p, principalAngle (edgeCurl (circleEdges v) p) = angleLocal a p v :=
    Filter.eventually_all.mpr fun p => principalEdgeAngle_locally_affine a p (hNoCut p)
  filter_upwards [H] with v hv
  simp only [edgeFn,Function.comp_apply,parityObservable]
  simp only [hv]
  congr 2
  unfold angleLocal
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,curlLine_sum_zero,curlLine_sum_zero,sub_self,add_zero]

theorem parityObservable_chart_smooth (n : ℕ) (d : ℝ) (hd : 0<d) (hp : 2*d<Real.pi) :
    ContDiff ℝ (⊤ : ℕ∞) (edgeFn (parityObservable n d hd hp)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro a
  by_cases H : ∃ p, principalAngle (edgeCurl (circleEdges a) p) = Real.pi
  · obtain ⟨p,hp'⟩ := H
    exact contDiffAt_const.congr_of_eventuallyEq (parityObservable_locally_zero d hd hp a p hp')
  · have HH (p : Vertex n) : principalAngle (edgeCurl (circleEdges a) p) < Real.pi :=
      lt_of_le_of_ne (principalAngle_mem _).2 (fun h => H ⟨p,h⟩)
    apply ContDiffAt.congr_of_eventuallyEq _ (parityObservable_locally_product d hd hp a HH)
    apply ContDiffAt.mul _ contDiffAt_const
    apply contDiffAt_prod
    intro p _
    apply (ContDiffBump.contDiff _).contDiffAt.comp
    unfold angleLocal
    fun_prop

#print axioms parityObservable_chart_smooth
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open Set Filter MeasureTheory WilsonTorus
open scoped BigOperators Topology

theorem edge_single_abs {n : ℕ} (i j : Edge n) :
    |(Pi.single i (1:ℝ) : Edge n → ℝ) j| ≤ 1 := by
  by_cases H : j=i <;> simp [Pi.single_apply,H]

theorem curlLine_unit_bound {n : ℕ} (p : Vertex n) (j : Edge n) :
    |curlLine p (Pi.single j 1)| ≤ 4 := by
  rw [curlLine_apply]
  unfold edgeCurl horizontal vertical
  exact (abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (edge_single_abs j _) (edge_single_abs j _))) (edge_single_abs j _)))
    (edge_single_abs j _)) |>.trans (by norm_num)

theorem cutoff_deriv_bounded (d : ℝ) (hd : 0<d) (hp : 2*d<Real.pi) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Icc (-Real.pi) Real.pi,
      |deriv (cutoff d hd hp) x| ≤ B := by
  let f := fun x => |deriv (cutoff d hd hp) x|
  have hF : Continuous f := ((ContDiffBump.contDiff _ : ContDiff ℝ 1 (cutoff d hd hp)).continuous_deriv
    (by norm_num)).abs
  obtain ⟨B,hB⟩ := (isCompact_Icc.image hF).bddAbove
  exact ⟨max 0 B, le_max_left _ _, fun x hx => (hB ⟨x,hx,rfl⟩).trans (le_max_right _ _)⟩

theorem cutoff_deriv_interior (d : ℝ) (hd : 0<d) (hp : 2*d<Real.pi)
    (x : ℝ) (h : |x| < Real.pi-2*d) :
    deriv (cutoff d hd hp) x = 0 := by
  have H : ∀ᶠ y in 𝓝 x, |y| < Real.pi-2*d :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const h
  have E : (cutoff d hd hp : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => 1 := H.mono fun y hy => by
    apply ContDiffBump.one_of_mem_closedBall
    simpa [Metric.mem_closedBall,cutoff,Real.dist_eq] using hy.le
  exact ((hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq E).deriv

theorem angleLocal_direction {n : ℕ} (a : Edge n → ℝ) (p : Vertex n) (j : Edge n) (t : ℝ) :
    angleLocal a p (a+t • (Pi.single j (1:ℝ) : Edge n → ℝ)) =
      principalAngle (edgeCurl (circleEdges a) p) + t*curlLine p (Pi.single j 1) := by
  simp only [angleLocal,map_add,map_smul,smul_eq_mul]
  ring

theorem parityObservable_directional_estimate (n : ℕ) (d : ℝ) (hd : 0<d) (hp : 2*d<Real.pi)
    (B : ℝ) (hB : 0 ≤ B)
    (hC : ∀ x ∈ Icc (-Real.pi) Real.pi, |deriv (cutoff d hd hp) x| ≤ B)
    (a : Edge n → ℝ) (j : Edge n) :
      |fderiv ℝ (edgeFn (parityObservable n d hd hp)) a (Pi.single j 1)| ≤
        (if ∃ p : Vertex n, Real.pi-2*d ≤ |principalAngle (edgeCurl (circleEdges a) p)|
          then 4*B*(area n : ℝ) else 0) := by
  let u (p : Vertex n) := principalAngle (edgeCurl (circleEdges a) p)
  let s (p : Vertex n) := curlLine p (Pi.single j 1)
  let v (t : ℝ) : Edge n → ℝ := a+t • (Pi.single j (1:ℝ) : Edge n → ℝ)
  have hv : HasDerivAt v (Pi.single j 1) 0 := by
    simpa [v] using ((hasDerivAt_id (0:ℝ)).smul_const (Pi.single j (1:ℝ) : Edge n → ℝ)).const_add a
  have he : v 0 = a := by simp [v]
  have hx := ((parityObservable_chart_smooth n d hd hp).differentiable (by norm_num) a).hasFDerivAt
  rw [← he] at hx
  have hvD := hx.comp_hasDerivAt 0 hv
  rw [he] at hvD
  by_cases cut : ∃ p, u p = Real.pi
  · obtain ⟨p,hp'⟩ := cut
    have Eq := parityObservable_locally_zero d hd hp a p hp'
    have T : Tendsto v (𝓝 0) (𝓝 a) := by rw [← he]; exact hv.continuousAt
    have E : (fun t => edgeFn (parityObservable n d hd hp) (v t)) =ᶠ[𝓝 (0:ℝ)] fun _ => 0 :=
      T.eventually Eq
    rw [hvD.unique ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq E), abs_zero]
    split <;> positivity
  · have HH (p : Vertex n) : u p < Real.pi :=
      lt_of_le_of_ne (principalAngle_mem _).2 (fun h => cut ⟨p,h⟩)
    have Eq := parityObservable_locally_product d hd hp a HH
    have T : Tendsto v (𝓝 0) (𝓝 a) := by rw [← he]; exact hv.continuousAt
    let g (p : Vertex n) (t : ℝ) := cutoff d hd hp (u p+t*s p)
    let b (p : Vertex n) := deriv (cutoff d hd hp) (u p)*s p
    let phase := Real.cos ((∑ p, u p)/2)
    have E : (fun t => edgeFn (parityObservable n d hd hp) (v t)) =ᶠ[𝓝 (0:ℝ)]
        fun t => (∏ p, g p t)*phase := by
      have Y := T.eventually Eq
      filter_upwards [Y] with t ht
      simpa only [v,angleLocal_direction,u,s,g,phase] using ht
    have G (p : Vertex n) : HasDerivAt (g p) (b p) 0 := by
      have H := (ContDiffBump.contDiff _ : ContDiff ℝ 1 (cutoff d hd hp)).differentiable
        (by norm_num) (u p)
      have I := ((hasDerivAt_id (0:ℝ)).mul_const (s p)).const_add (u p)
      have J : HasDerivAt (cutoff d hd hp) (deriv (cutoff d hd hp) (u p)) (u p+0*s p) := by
        simpa using H.hasDerivAt
      simpa [g,b] using J.comp 0 I
    let Y := ∑ i : Vertex n, (∏ k ∈ (Finset.univ : Finset (Vertex n)).erase i, g k 0) * b i
    have hg : HasDerivAt (fun t => ∏ p, g p t) Y 0 :=
      HasDerivAt.fun_finset_prod (fun i _ => G i)
    rw [hvD.unique ((hg.mul_const phase).congr_of_eventuallyEq E)]
    split_ifs with H
    · have Hp : |phase| ≤ 1 := Real.abs_cos_le_one _
      have absG (k : Vertex n) : |g k 0| ≤ 1 := by
        rw [abs_of_nonneg (ContDiffBump.nonneg _)]
        exact ContDiffBump.le_one _
      have hprod (i : Vertex n) : |∏ k ∈ (Finset.univ : Finset (Vertex n)).erase i,g k 0| ≤ 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun k _ => absG k)
      have hb (i : Vertex n) : |b i| ≤ 4*B := by
        dsimp [b,s]
        rw [abs_mul,mul_comm 4 B]
        exact mul_le_mul (hC _ (Ioc_subset_Icc_self (principalAngle_mem _))) (curlLine_unit_bound _ _)
          (abs_nonneg _) hB
      have hY : |Y| ≤ 4*B*(area n : ℝ) := by
        unfold Y
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        calc
          _ ≤ ∑ _ : Vertex n, (4*B) := by
            apply Finset.sum_le_sum
            intro i _
            rw [abs_mul]
            exact (mul_le_mul (hprod i) (hb i) (abs_nonneg _) (by positivity)).trans_eq (one_mul _)
          _ = _ := by simp [area,pow_two,mul_comm,mul_left_comm]
      rw [abs_mul]
      exact (mul_le_mul hY Hp (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    · have hh (p : Vertex n) : |u p| < Real.pi-2*d := lt_of_not_ge (fun hp' => H ⟨p,hp'⟩)
      have h0 (p : Vertex n) : b p = 0 := by simp [b,cutoff_deriv_interior d hd hp _ (hh p)]
      simp [Y,h0]

#print axioms parityObservable_directional_estimate
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory

theorem parity_variance_lower {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : BoundedMeasurable f)
    (S T : Set X) (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hS : ∀ x ∈ S, f x = 1) (hT : ∀ x ∈ T, f x = -1) :
    min (μ.real S) (μ.real T) ≤ variance f μ := by
  let b := ∫ x, f x ∂μ
  have hI : Integrable (fun x => (f x-b)^2) μ :=
    ((hf.sub (BoundedMeasurable.const _)).sq).integrable μ
  rw [variance_eq_integral hf.measurable.aemeasurable]
  change _ ≤ ∫ x, (f x-b)^2 ∂μ
  have hL (A : Set X) (hA : MeasurableSet A) (h : ∀ x ∈ A, 1 ≤ (f x-b)^2) :
      μ.real A ≤ ∫ x, (f x-b)^2 ∂μ := by
    have B := integral_mono_ae ((integrable_const (1:ℝ)).indicator hA) hI
      (Filter.Eventually.of_forall fun x => by
        by_cases hx : x ∈ A
        · simpa [Set.indicator_of_mem hx] using h x hx
        · simpa [Set.indicator_of_notMem hx] using sq_nonneg (f x-b))
    simpa [integral_indicator hA,Measure.real,Measure.restrict_apply MeasurableSet.univ] using B
  by_cases H : 0 ≤ b
  · exact (min_le_right ..).trans (hL T ht fun x hx => by
      rw [hT x hx]
      nlinarith [sq_nonneg b])
  · exact (min_le_left ..).trans (hL S hs fun x hx => by
      rw [hS x hx]
      nlinarith [sq_nonneg b])

#print axioms parity_variance_lower
end WilsonUpper
end
