import VBPeakLimit
import SmoothLegs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance

def vbPrimitive (q : ℝ→ℝ) (x : ℝ) := ∫ y in (0:ℝ)..x, q y

theorem vb_primitive_deriv {q : ℝ→ℝ} (hq : Continuous q) (x : ℝ) :
    HasDerivAt (vbPrimitive q) (q x) x :=
  intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable ..)
    hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt

theorem vb_primitive_smooth {q : ℝ→ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (vbPrimitive q) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (vb_primitive_deriv hq.continuous x).differentiableAt,?_⟩
  rw [show deriv (vbPrimitive q)=q from funext fun x => (vb_primitive_deriv hq.continuous x).deriv]
  exact hq

theorem vb_primitive_deck {q : ℝ→ℝ} (hq : Continuous q) (hp : Periodic q turn) (x : ℝ) :
    vbPrimitive q (x+turn)=vbPrimitive q x+vbPrimitive q turn := by
  unfold vbPrimitive
  rw [←intervalIntegral.integral_add_adjacent_intervals (hq.intervalIntegrable 0 x) (hq.intervalIntegrable x (x+turn))]
  congr 1
  simpa using hp.intervalIntegral_add_eq x 0

theorem vb_primitive_strict {q : ℝ→ℝ} (hq : Continuous q) (hp : ∀ x,0<q x) :
    StrictMono (vbPrimitive q) :=
  strictMono_of_deriv_pos (fun x => (vb_primitive_deriv hq x).deriv.symm ▸ hp x)

theorem vb_primitive_surj {q : ℝ→ℝ} (hq : Continuous q) (hp : ∀ x,0<q x) (hper : Periodic q turn) :
    Surjective (vbPrimitive q) := by
  have hT : 0<vbPrimitive q turn := by
    have H := vb_primitive_strict hq hp (show (0:ℝ)<turn by unfold turn; positivity)
    simpa [vbPrimitive] using H
  have hpos (n : ℕ) : vbPrimitive q ((n:ℝ)*turn)=(n:ℝ)*vbPrimitive q turn := by
    induction n with
    | zero=>simp [vbPrimitive]
    | succ n ih=>rw [Nat.cast_succ,add_mul,one_mul,vb_primitive_deck hq hper,ih,add_mul,one_mul]
  have hneg (n : ℕ) : vbPrimitive q (-(n:ℝ)*turn)=-(n:ℝ)*vbPrimitive q turn := by
    induction n with
    | zero=>simp [vbPrimitive]
    | succ n ih=>
      have he : (-(n+1:ℝ)*turn)+turn=-(n:ℝ)*turn := by ring
      have hh := vb_primitive_deck hq hper (-(n+1:ℝ)*turn)
      rw [he,ih] at hh
      push_cast
      linarith
  intro y
  obtain ⟨n,hn⟩ := exists_nat_gt (|y| / vbPrimitive q turn)
  have h := (div_lt_iff₀ hT).mp hn
  have hh : y ∈ Icc (vbPrimitive q (-(n:ℝ)*turn)) (vbPrimitive q ((n:ℝ)*turn)) := by
    rw [hpos,hneg,neg_mul]
    exact ⟨by linarith [neg_abs_le y],by linarith [le_abs_self y]⟩
  exact intermediate_value_univ _ _ (by
    have H : Continuous (vbPrimitive q) := continuous_iff_continuousAt.mpr fun x => (vb_primitive_deriv hq x).continuousAt
    exact H) hh

def vbPrimitiveIso {q : ℝ→ℝ} (hq : Continuous q) (hp : ∀ x,0<q x) (hper : Periodic q turn) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ (vb_primitive_strict hq hp) (vb_primitive_surj hq hp hper)

theorem vb_primitive_inv_smooth {q : ℝ→ℝ} (hq : ContDiff ℝ ∞ q) (hp : ∀ x,0<q x) (hper : Periodic q turn) :
    ContDiff ℝ ∞ (vbPrimitiveIso hq.continuous hp hper).symm := by
  let e := (vbPrimitiveIso hq.continuous hp hper).toHomeomorph
  change ContDiff ℝ ∞ (e.symm : ℝ→ℝ)
  exact e.contDiff_symm_deriv (fun x => (hp x).ne') (vb_primitive_deriv hq.continuous) (vb_primitive_smooth hq)

#print axioms vb_primitive_deck
#print axioms vb_primitive_surj
#print axioms vb_primitive_inv_smooth
end VirasoroFull
