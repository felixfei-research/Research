import RobinActualGraphInjective
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal
namespace RobinFull
variable {dim : ℕ}

def dilation (c : Point dim) (s : ℝ) (z : Point dim) : Point dim := c+s • (z-c)

theorem dilation_continuous (c : Point dim) (s : ℝ) : Continuous (dilation c s) := by
  unfold dilation; fun_prop

theorem dilation_inward (D : Region dim) {c : Point dim} (hc : c∈D.carrier)
    {s : ℝ} (hs : 0≤s) (hs1 : s<1) :
    dilation c s '' closure D.carrier ⊆ D.carrier := by
  rintro z ⟨x,hx,rfl⟩
  have H := D.convex.combo_interior_closure_mem_interior
    (show c∈interior D.carrier by rwa [D.open_carrier.interior_eq]) hx
    (show 0<1-s by linarith) hs (show 1-s+s=1 by ring)
  rw [D.open_carrier.interior_eq] at H
  convert H using 1
  unfold dilation
  module

def dilationEquiv (c : Point dim) (s : ℝ) (hs : s≠0) : Point dim ≃ᵐ Point dim :=
  (MeasurableEquiv.addLeft (-c)).trans
    ((Homeomorph.smul (Units.mk0 s hs)).toMeasurableEquiv.trans (MeasurableEquiv.addLeft c))

theorem dilation_equiv_apply (c : Point dim) (s : ℝ) (hs : s≠0) (z : Point dim) :
    dilationEquiv c s hs z = dilation c s z := by
  change c+s • (-c+z)=c+s • (z-c)
  abel_nf

theorem dilation_volume (c : Point dim) {s : ℝ} (hs : 0<s) :
    Measure.map (dilation c s) volume = ENNReal.ofReal (s^dim)⁻¹ • (volume : Measure (Point dim)) := by
  have hEq : dilation c s = (fun x : Point dim => c+x) ∘ (s • ·) ∘ (fun x : Point dim => -c+x) := by
    funext x
    unfold dilation
    simp only [Function.comp_apply,sub_eq_add_neg,add_comm]
  have hA : Measure.map (fun x : Point dim => -c+x) volume=volume := (measurePreserving_add_left volume (-c)).map_eq
  have hC : Measure.map (fun x : Point dim => c+x) volume=volume := (measurePreserving_add_left volume c).map_eq
  have hB := Measure.map_addHaar_smul (volume : Measure (Point dim)) hs.ne'
  have hma : Measurable (fun x : Point dim => -c+x) := measurable_const.add measurable_id
  have hmc : Measurable (fun x : Point dim => c+x) := measurable_const.add measurable_id
  have hmb : Measurable (fun x : Point dim => s • x) := measurable_const_smul s
  rw [hEq,←Measure.map_map hmc (hmb.comp hma),←Measure.map_map hmb hma,hA,hB]
  rw [finrank_euclideanSpace, Fintype.card_fin,abs_of_pos (inv_pos.mpr (pow_pos hs _)),Measure.map_smul,hC]

theorem dilation_restrict_volume_le (D : Region dim) {c : Point dim} (hc : c∈D.carrier)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    Measure.map (dilation c s) (BulkMeasure D.carrier) ≤
      ENNReal.ofReal (s^dim)⁻¹ • BulkMeasure D.carrier := by
  have H := dilation_inward D hc hs.le hs1
  have H' : dilation c s '' D.carrier ⊆ D.carrier := (image_mono subset_closure).trans H
  have hme := (dilation_continuous c s).measurable
  have hpre : D.carrier ⊆ dilation c s ⁻¹' D.carrier := by
    intro z hz
    exact H' (mem_image_of_mem _ hz)
  calc
    _ ≤ Measure.map (dilation c s) (volume.restrict (dilation c s ⁻¹' D.carrier)) :=
      Measure.map_mono (Measure.restrict_mono hpre le_rfl) hme
    _ = (Measure.map (dilation c s) volume).restrict D.carrier :=
      (Measure.restrict_map hme D.open_carrier.measurableSet).symm
    _ = _ := by rw [dilation_volume c hs,Measure.restrict_smul]

theorem dilation_ball_margin (D : Region dim) {c : Point dim} (hc : c∈D.carrier)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    ∃ ε : ℝ, 0<ε ∧ ∀ z∈closure D.carrier, closedBall (dilation c s z) ε ⊆ D.carrier := by
  have hK := D.compactClosure.image (dilation_continuous c s)
  obtain ⟨ε,hε,H⟩ := hK.exists_cthickening_subset_open D.open_carrier (dilation_inward D hc hs.le hs1)
  exact ⟨ε,hε,fun z hz => (closedBall_subset_cthickening (mem_image_of_mem _ hz) ε).trans H⟩

#print axioms dilation_inward
#print axioms dilation_volume
#print axioms dilation_restrict_volume_le
#print axioms dilation_ball_margin
end RobinFull
