import LondonActualWeightedDipole
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace LondonLower
noncomputable section
open Set MeasureTheory Metric
open scoped BigOperators
set_option maxHeartbeats 1200000

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

/-- Actual adaptive balls are disjoint even for very nonuniform spacing. -/
theorem actual_adaptive_balls_disjoint {E:Type*} [MetricSpace E]
    (y:ι→E) (s ell:ι→ℝ) (hs:∀i,0<s i)
    (hsep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hsmall:∀i,ell i≤s i/100):
    ∀i j,i≠j→Disjoint (ball (y i) (ell i)) (ball (y j) (ell j)) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  have H:=dist_triangle (y i) x (y j)
  rw [dist_comm (y i) x] at H
  have h1:=Metric.mem_ball.mp hx
  have h2:=Metric.mem_ball.mp hy
  have A:=hsep i j hij
  have B:=hsep j i hij.symm
  rw [dist_comm] at B
  linarith only [H,h1,h2,A,B,hsmall i,hsmall j,hs i]

/-- At most one enlarged ionic or neutral neighborhood can meet a
fixed exterior charge center. -/
theorem actual_exterior_unique_neighborhood {E:Type*} [MetricSpace E]
    (y:ι→E) (s ell:ι→ℝ) (hs:∀i,0<s i)
    (hsep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hsmall:∀i,ell i≤s i/100) (x:E) {i j:ι}
    (hi:x∈ball (y i) (ell i)) (hj:x∈ball (y j) (ell j)):i=j:=by
  by_contra h
  exact Set.disjoint_left.mp (actual_adaptive_balls_disjoint y s ell hs hsep hsmall i j h) hi hj

/-- Disjoint actual integrable field energy can be spent at most once. -/
theorem actual_disjoint_field_integral {E:Type*} [MeasurableSpace E]
    (μ:Measure E) (B:ι→Set E) (F:E→ℝ)
    (hB:∀i,MeasurableSet (B i)) (hDisj:∀i j,i≠j→Disjoint (B i) (B j))
    (hF:Integrable F μ) (hN:∀x,0≤F x):
    (∑ i,∫ x in B i,F x ∂μ)≤∫ x,F x ∂μ:=by
  have hI(i:ι):Integrable ((B i).indicator F) μ:=hF.indicator (hB i)
  simp_rw [←integral_indicator (hB _)]
  rw [←integral_finset_sum _ (fun i _=>hI i)]
  apply integral_mono (integrable_finset_sum _ (fun i _=>hI i)) hF
  intro x
  change (∑ i,(B i).indicator F x)≤F x
  by_cases h:∃i,x∈B i
  · obtain ⟨j,hj⟩:=h
    rw [Finset.sum_eq_single j]
    · rw [indicator_of_mem hj]
    · intro i _ hij
      have hi:x∉B i:=fun hi=>Set.disjoint_left.mp (hDisj i j hij) hi hj
      exact indicator_of_notMem hi _
    · simp
  · have H:∀i,x∉B i:=fun i hi=>h ⟨i,hi⟩
    simp [indicator_of_notMem (H _)]
    exact hN x

/-- Actual geometric summation of local Cauchy–Schwarz field bounds;
T_i=Mℓ_i and disjoint neighborhoods prevent N-loss. The usual Coulomb
identity and local smoothing-kernel bound are the displayed inputs. -/
theorem actual_defect_field_budget {E:Type*} [MeasurableSpace E]
    (μ:Measure E) (B:ι→Set E) (F:E→ℝ)
    (hB:∀i,MeasurableSet (B i)) (hDisj:∀i j,i≠j→Disjoint (B i) (B j))
    (hF:Integrable F μ) (hN:∀x,0≤F x)
    (ell t:ι→ℝ) {L M C D:ℝ} (hL:0<L) (hM:0<M) (hC:0≤C)
    (hEll:∀i,L≤ell i)
    (hLocal:∀i,(t i)^2≤C/(M*ell i)^3*(∫ x in B i,F x ∂μ))
    (hCoulomb:(∫ x,F x ∂μ)=(8*Real.pi)*D):
    (∑ i,(ell i)^2*(t i)^2)≤(8*Real.pi*C/(M^3*L))*D:=by
  have hTot:=actual_disjoint_field_integral μ B F hB hDisj hF hN
  have hOne(i:ι):(ell i)^2*(t i)^2≤C/(M^3*L)*(∫x in B i,F x ∂μ):=by
    have hi:0<ell i:=hL.trans_le (hEll i)
    have hInt:0≤∫ x in B i,F x ∂μ:=integral_nonneg hN
    have H:=mul_le_mul_of_nonneg_left (hLocal i) (sq_nonneg (ell i))
    have E:(ell i)^2*(C/(M*ell i)^3*(∫ x in B i,F x ∂μ))=
        C/(M^3*ell i)*(∫ x in B i,F x ∂μ):=by
      field_simp [hi.ne',hM.ne']
      <;> ring
    rw [E] at H
    have H1:C/(M^3*ell i)≤C/(M^3*L):=
      div_le_div_of_nonneg_left hC (by positivity) (mul_le_mul_of_nonneg_left (hEll i) (by positivity))
    exact H.trans (mul_le_mul_of_nonneg_right H1 hInt)
  have H:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hOne i)
  rw [←Finset.mul_sum] at H
  have HH:=mul_le_mul_of_nonneg_left hTot (show 0≤C/(M^3*L) by positivity)
  rw [hCoulomb] at HH
  exact H.trans (HH.trans_eq (by ring))

/-- Actual scalar Young estimate used for each neutral coupling after
ground compression and mixed/excited block estimates. -/
theorem actual_defect_neutral_young {β a q mass d W:ℝ}
    (hβ:0<β) (ha:0≤a) (hq:0≤q) (hm:0≤mass)
    (hW:-|d| *mass^2-3*a*q*mass≤W):
    -β*q^2-(|d|+9*a^2/(4*β))*mass^2≤W:=by
  have H:=sq_nonneg (2*β*q-3*a*mass)
  have E:0≤4*β*(β*q^2+9*a^2/(4*β)*mass^2-3*a*q*mass):=by
    convert H using 1
    field_simp [hβ.ne']
    <;> ring
  have hP:0≤β*q^2+9*a^2/(4*β)*mass^2-3*a*q*mass:=
    nonneg_of_mul_nonneg_right E (by positivity:0<4*β)
  nlinarith only [hP,hW]

#print axioms actual_adaptive_balls_disjoint
#print axioms actual_exterior_unique_neighborhood
#print axioms actual_disjoint_field_integral
#print axioms actual_defect_field_budget
#print axioms actual_defect_neutral_young
end
end LondonLower
