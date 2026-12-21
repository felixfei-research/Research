import SteklovCellVerticalEnergy
import Mathlib.Analysis.Calculus.Rademacher

/-!
The two-dimensional integral comparison on the actual affine convex patch.
Differentiability is needed only almost everywhere and comes from the
already pinned Lipschitz/Rademacher API.  The vertical cuts have no
pointwise gradient requirement.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Interval Topology NNReal

namespace SharpSteklov

def cutExtendTest (l r : ℝ) (u : PlanarTest) : PlanarTest := fun x y =>
  cutExtend l r u (x,y)

theorem cutExtend_energy_inside {l r : ℝ} {u : PlanarTest} {x : ℝ}
    (hx : x ∈ Ioo l r) (z : ℝ) :
    probeEnergyDensity (cutExtendTest l r u) x z = probeEnergyDensity u x z := by
  have hx' : x ∈ Icc l r := ⟨hx.1.le,hx.2.le⟩
  have hEq : (fun s : ℝ => cutExtendTest l r u s z) =ᶠ[𝓝 x] (fun s => u s z) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
    exact cutExtend_inside u (z := (s,z)) ⟨hs.1.le,hs.2.le⟩
  have hEq' : cutExtendTest l r u x = u x := by
    funext t
    exact cutExtend_inside u (z := (x,t)) hx'
  unfold probeEnergyDensity
  rw [hEq.deriv_eq,hEq']

theorem cutExtend_energy_outside {l r : ℝ} {u : PlanarTest} {x : ℝ}
    (hx : x ∉ Icc l r) (z : ℝ) :
    probeEnergyDensity (cutExtendTest l r u) x z = 0 := by
  have hxO : (Icc l r)ᶜ ∈ 𝓝 x := isClosed_Icc.isOpen_compl.mem_nhds hx
  have hEq : (fun s : ℝ => cutExtendTest l r u s z) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hxO] with s hs
    exact cutExtend_outside u (z := (s,z)) hs
  have hEq' : cutExtendTest l r u x = fun _ => (0 : ℝ) := by
    funext t
    exact cutExtend_outside u (z := (x,t)) hx
  unfold probeEnergyDensity
  rw [hEq.deriv_eq,hEq']
  simp

theorem ae_diffAt_Icc_of_lipschitzOn {l r : ℝ} {a : ℝ → ℝ} {K : ℝ≥0}
    (ha : LipschitzOnWith K a (Icc l r)) :
    ∀ᵐ x ∂volume.restrict (Icc l r), DifferentiableAt ℝ a x := by
  have haD := ha.ae_differentiableWithinAt (μ := volume) measurableSet_Icc
  have hNe (t : ℝ) : ∀ᵐ x ∂volume.restrict (Icc l r), x ≠ t := by
    apply ae_iff.mpr
    have e : {x : ℝ | ¬ x ≠ t} = ({t} : Set ℝ) := by ext x; simp
    rw [e,Measure.restrict_apply (measurableSet_singleton t)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton t)
  filter_upwards [haD, ae_restrict_mem measurableSet_Icc,hNe l,hNe r] with x hd hx hxl hxr
  apply hd.differentiableAt
  exact Filter.mem_of_superset (Ioo_mem_nhds (lt_of_le_of_ne hx.1 hxl.symm)
      (lt_of_le_of_ne hx.2 hxr)) Ioo_subset_Icc_self

def physicalCellVerticalEnergy (a c : ℝ → ℝ) (u : PlanarTest) (h : ℝ) (x : ℝ) : ℝ :=
  ∫ z in a x*(-h)+c x..a x*h+c x, probeEnergyDensity (affineVerticalTest a c u) x z

def flatCellVerticalEnergy (u : PlanarTest) (h : ℝ) (x : ℝ) : ℝ :=
  ∫ y in -h..h, probeEnergyDensity u x y

theorem steklov_true_cell_bulk_comparison {l r h η : ℝ} {a c : ℝ → ℝ} {u : PlanarTest}
    {Ka Kc : ℝ≥0} (hlr : l ≤ r) (hh : 0 < h)
    (hη : 0 ≤ η) (hsmall : η ≤ 1/2)
    (ha : LipschitzOnWith Ka a (Icc l r)) (hc : LipschitzOnWith Kc c (Icc l r))
    (hu : ∀ p, DifferentiableAt ℝ (fun z : ℝ × ℝ => u z.1 z.2) p)
    (hNear : ∀ᵐ x ∂volume.restrict (Icc l r), 1-η ≤ a x ∧ a x ≤ 1+η ∧
      (∀ y ∈ Icc (-h) h, |deriv c x+deriv a x*y| ≤ η))
    (hVert : ∀ᵐ x ∂volume.restrict (Icc l r),
      IntervalIntegrable (fun y : ℝ => a x *
        probeEnergyDensity (affineVerticalTest a c u) x (a x*y+c x)) volume (-h) h ∧
      IntervalIntegrable (fun y => (1+4*η)*probeEnergyDensity u x y) volume (-h) h)
    (hPhys : IntervalIntegrable (physicalCellVerticalEnergy a c u h) volume l r)
    (hFlat : IntervalIntegrable (fun x => (1+4*η)*flatCellVerticalEnergy u h x) volume l r) :
    (∫ x in l..r, physicalCellVerticalEnergy a c u h x) ≤
      (1+4*η)*(∫ x in l..r, flatCellVerticalEnergy u h x) := by
  have hs : physicalCellVerticalEnergy a c u h ≤ᵐ[volume.restrict (Icc l r)]
      fun x => (1+4*η)*flatCellVerticalEnergy u h x := by
    filter_upwards [ae_diffAt_Icc_of_lipschitzOn ha,ae_diffAt_Icc_of_lipschitzOn hc,
      hNear,hVert] with x hax hcx hn hv
    exact steklov_cell_vertical_energy_le hh hax.hasDerivAt hcx.hasDerivAt
      (fun y _ => hu (x,y)) hη hsmall hn.1 hn.2.1 hn.2.2 hv.1 hv.2
  have h := intervalIntegral.integral_mono_ae_restrict hlr hPhys hFlat hs
  rwa [intervalIntegral.integral_const_mul] at h

#print axioms cutExtend_energy_inside
#print axioms steklov_true_cell_bulk_comparison

end SharpSteklov
