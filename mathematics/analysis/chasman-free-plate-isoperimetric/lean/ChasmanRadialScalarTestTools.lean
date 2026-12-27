import ChasmanActualRegularModeSmooth
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 650000

def plateScalarCutoff (A a b B:ℝ)(x:ℝ):ℝ:=
  Real.smoothTransition ((x-A)/(a-A))*Real.smoothTransition ((B-x)/(B-b))

lemma plate_scalar_cutoff_smooth (A a b B:ℝ):ContDiff ℝ plateSmoothOrder (plateScalarCutoff A a b B):=by
  unfold plateScalarCutoff
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma plate_scalar_cutoff_bound (A a b B x:ℝ):0≤plateScalarCutoff A a b B x∧plateScalarCutoff A a b B x≤1:=by
  unfold plateScalarCutoff
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · calc
      _ ≤ 1*Real.smoothTransition ((B-x)/(B-b)) :=
        mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      _ ≤ 1 := by simpa using Real.smoothTransition.le_one ((B-x)/(B-b))

lemma plate_scalar_cutoff_one {A a b B x:ℝ}(hA:A<a)(hB:b<B)(hx:x∈Icc a b):
    plateScalarCutoff A a b B x=1:=by
  unfold plateScalarCutoff
  rw [Real.smoothTransition.one_of_one_le (by
    apply (le_div_iff₀ (sub_pos.mpr hA)).2
    linarith [hx.1]),Real.smoothTransition.one_of_one_le (by
    apply (le_div_iff₀ (sub_pos.mpr hB)).2
    linarith [hx.2]),mul_one]

lemma plate_scalar_cutoff_outside {A a b B x:ℝ}(hA:A<a)(hB:b<B)(hx:x∉Icc A B):
    plateScalarCutoff A a b B x=0:=by
  unfold plateScalarCutoff
  have H:x<A∨B<x:=by
    by_contra! he
    exact hx ⟨he.1,he.2⟩
  rcases H with H|H
  · have Z:Real.smoothTransition ((x-A)/(a-A))=0:=Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    rw [Z,zero_mul]
  · have Z:Real.smoothTransition ((B-x)/(B-b))=0:=Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    rw [Z,mul_zero]

lemma plate_scalar_cutoff_tsupport {A a b B:ℝ}(hA:A<a)(hB:b<B):
    tsupport (plateScalarCutoff A a b B)⊆Icc A B:=by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra H
  exact hx (plate_scalar_cutoff_outside hA hB H)

lemma plate_scalar_cutoff_mul_support {A a b B:ℝ}(hA:A<a)(hB:b<B)(g:ℝ→ℝ):
    tsupport (fun x=>plateScalarCutoff A a b B x*g x)⊆Icc A B:=
  tsupport_mul_subset_left.trans (plate_scalar_cutoff_tsupport hA hB)

def plateCompactApprox (K:Set ℝ)(n:ℕ)(x:ℝ):ℝ:=max (1-((n:ℝ)+1)*infDist x K) 0

lemma plate_compact_approx_uniformContinuous (K:Set ℝ)(n:ℕ):
    UniformContinuous (plateCompactApprox K n):=by
  have H:UniformContinuous (fun x:ℝ=>1-((n:ℝ)+1)*infDist x K):=
    uniformContinuous_const.sub ((uniformContinuous_infDist_pt K).const_smul ((n:ℝ)+1))
  have L:LipschitzWith (max 1 0) (fun x:ℝ=>max x 0):=(LipschitzWith.id).max (LipschitzWith.const 0)
  exact L.uniformContinuous.comp H

lemma plate_compact_approx_range (K:Set ℝ)(n:ℕ)(x:ℝ):
    0≤plateCompactApprox K n x ∧ plateCompactApprox K n x≤1:=by
  unfold plateCompactApprox
  exact ⟨le_max_right _ _,max_le (by nlinarith [infDist_nonneg (x:=x) (s:=K)]) (by norm_num)⟩

lemma plate_compact_approx_eventually_indicator {K:Set ℝ}(hK:IsCompact K)(hNe:K.Nonempty)(x:ℝ):
    ∀ᶠn:ℕ in atTop,plateCompactApprox K n x=K.indicator (fun _:ℝ=>1) x:=by
  by_cases hx:x∈K
  · exact Eventually.of_forall (fun n=>by simp [plateCompactApprox,infDist_zero_of_mem hx,hx])
  have hp:0 < infDist x K:=(hK.isClosed.notMem_iff_infDist_pos hNe).mp hx
  obtain ⟨N,hN⟩:=exists_nat_gt (1/infDist x K)
  refine eventually_atTop.2 ⟨N,?_⟩
  intro n hn
  have H:(N:ℝ)≤n:=by exact_mod_cast hn
  have H':1/infDist x K≤(n:ℝ)+1:=by linarith
  have P:1≤((n:ℝ)+1)*infDist x K:=(div_le_iff₀ hp).mp H'
  simp [plateCompactApprox,hx,max_eq_right (by linarith only [P]:1-((n:ℝ)+1)*infDist x K≤0)]

/-- Smooth compact tests approximate every indicator of a compact set
inside the scalar open interval, pointwise (even on its boundary),
with a fixed enclosing compact support and a uniform absolute bound. -/
theorem plate_actual_compact_test_approx {A a b B:ℝ}(hA:A<a)(hB:b<B){K:Set ℝ}
    (hK:IsCompact K)(hNe:K.Nonempty)(hSub:K⊆Icc a b):
    ∃g:ℕ→ℝ→ℝ,(∀n,ContDiff ℝ plateSmoothOrder (g n))∧
    (∀n,HasCompactSupport (g n))∧(∀n,tsupport (g n)⊆Icc A B)∧
    (∀n x,|g n x|≤2)∧
    (∀x,Tendsto (fun n=>g n x) atTop (𝓝 (K.indicator (fun _:ℝ=>1) x))):=by
  have E(n:ℕ):∃f:ℝ→ℝ,ContDiff ℝ plateSmoothOrder f∧
      ∀x,dist (f x) (plateCompactApprox K n x)<1/((n:ℝ)+1):=
    (plate_compact_approx_uniformContinuous K n).exists_contDiff_dist_le (by positivity)
  choose f hf hdist using E
  let χ:=plateScalarCutoff A a b B
  let g(n:ℕ)(x:ℝ):ℝ:=χ x*f n x
  have hc:ContDiff ℝ plateSmoothOrder χ:=plate_scalar_cutoff_smooth A a b B
  have hSupport(n:ℕ):tsupport (g n)⊆Icc A B:=plate_scalar_cutoff_mul_support hA hB (f n)
  refine ⟨g,fun n=>hc.mul (hf n),fun n=>HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans (hSupport n)),hSupport,?_,?_⟩
  · intro n x
    have R:=plate_compact_approx_range K n x
    have HH:=hdist n x
    rw [Real.dist_eq,abs_lt] at HH
    have hε:1/((n:ℝ)+1)≤1:=by
      apply (div_le_iff₀ (by positivity:0<(n:ℝ)+1)).2
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hF:|f n x|≤2:=abs_le.mpr ⟨by linarith [HH.1,R.1,hε],by linarith [HH.2,R.2,hε]⟩
    have hC:=plate_scalar_cutoff_bound A a b B x
    change |χ x*f n x|≤2
    rw [abs_mul,abs_of_nonneg hC.1]
    exact (mul_le_mul_of_nonneg_right hC.2 (abs_nonneg _)).trans (by simpa using hF)
  · intro x
    have hfLim:Tendsto (fun n=>f n x) atTop (𝓝 (K.indicator (fun _:ℝ=>1) x)):=by
      apply Metric.tendsto_atTop.2
      intro ε hε
      have hSmall:=Metric.tendsto_atTop.1 (tendsto_one_div_add_atTop_nhds_zero_nat) ε hε
      obtain ⟨N,hN⟩:=hSmall
      obtain ⟨M,hM⟩:=eventually_atTop.1 (plate_compact_approx_eventually_indicator hK hNe x)
      refine ⟨max N M,fun n hn=>?_⟩
      have D:=hdist n x
      rw [hM n ((le_max_right _ _).trans hn)] at D
      have B':dist (1/((n:ℝ)+1)) 0<ε:=hN n ((le_max_left _ _).trans hn)
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at B'
      exact D.trans B'
    have hX:χ x*K.indicator (fun _:ℝ=>1) x=K.indicator (fun _:ℝ=>1) x:=by
      by_cases hx:x∈K
      · simp [hx,χ,plate_scalar_cutoff_one hA hB (hSub hx)]
      · simp [hx]
    have Y:Tendsto (fun n=>χ x*f n x) atTop (𝓝 (χ x*K.indicator (fun _:ℝ=>1) x)):=tendsto_const_nhds.mul hfLim
    rwa [hX] at Y

#print axioms plate_scalar_cutoff_tsupport
#print axioms plate_actual_compact_test_approx
end
end ChasmanFreePlate
