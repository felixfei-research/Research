import SteklovGraphInjective
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal
namespace SharpSteklov

def steklovDilation (c : Plane) (s : ℝ) (z : Plane) : Plane := c+s • (z-c)

theorem steklov_dilation_continuous (c : Plane) (s : ℝ) : Continuous (steklovDilation c s) := by
  unfold steklovDilation; fun_prop

theorem steklov_dilation_inward (K : DiameterAlignedBody) {c : Plane} (hc : c∈interior K.carrier)
    {s : ℝ} (hs : 0≤s) (hs1 : s<1) :
    steklovDilation c s '' K.carrier ⊆ interior K.carrier := by
  rintro z ⟨x,hx,rfl⟩
  have H : steklovGauge K.carrier c (x-c)≤1 := by
    apply (gauge_le_one_iff_mem_closure (steklov_centered_convex K.convex c)
      (steklov_centered_nhds hc)).2
    apply subset_closure
    unfold steklovCentered
    rw [mem_vadd_set_iff_neg_vadd_mem]
    simpa [add_comm] using hx
  apply (steklov_gauge_interior K.convex hc (z:=s • (x-c))).1
  unfold steklovGauge at *
  rw [gauge_smul_of_nonneg hs,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left H hs).trans_lt (by simpa using hs1)

def steklovDilationEquiv (c : Plane) (s : ℝ) (hs : s≠0) : Plane ≃ᵐ Plane :=
  (MeasurableEquiv.addLeft (-c)).trans
    ((Homeomorph.smul (Units.mk0 s hs)).toMeasurableEquiv.trans (MeasurableEquiv.addLeft c))

theorem steklov_dilation_equiv_apply (c : Plane) (s : ℝ) (hs : s≠0) (z : Plane) :
    steklovDilationEquiv c s hs z=steklovDilation c s z := by
  change c+s • (-c+z)=c+s • (z-c)
  abel_nf

theorem steklov_dilation_volume (c : Plane) {s : ℝ} (hs : 0<s) :
    Measure.map (steklovDilation c s) volume=ENNReal.ofReal (s^2)⁻¹ • (volume:Measure Plane) := by
  have hEq : steklovDilation c s = (fun x : Plane=>c+x) ∘ (s • ·) ∘ (fun x : Plane=>-c+x) := by
    funext x
    unfold steklovDilation
    simp only [Function.comp_apply,sub_eq_add_neg,add_comm]
  have hA : Measure.map (fun x : Plane=>-c+x) volume=volume:=(measurePreserving_add_left volume (-c)).map_eq
  have hC : Measure.map (fun x : Plane=>c+x) volume=volume:=(measurePreserving_add_left volume c).map_eq
  have hB := Measure.map_addHaar_smul (volume:Measure Plane) hs.ne'
  have hma : Measurable (fun x : Plane=>-c+x) := measurable_const.add measurable_id
  have hmc : Measurable (fun x : Plane=>c+x) := measurable_const.add measurable_id
  have hmb : Measurable (fun x : Plane=>s • x) := measurable_const_smul s
  rw [hEq,←Measure.map_map hmc (hmb.comp hma),←Measure.map_map hmb hma,hA,hB]
  rw [finrank_euclideanSpace, Fintype.card_fin,abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs)),Measure.map_smul,hC]

theorem steklov_dilation_restrict_volume_le (K : DiameterAlignedBody) {c : Plane} (hc : c∈interior K.carrier)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    Measure.map (steklovDilation c s) (steklovInteriorVolume K) ≤
      ENNReal.ofReal (s^2)⁻¹ • steklovInteriorVolume K := by
  let D:=interior K.carrier
  have H := steklov_dilation_inward K hc hs.le hs1
  have H' : steklovDilation c s '' D⊆D := (image_mono interior_subset).trans H
  have hme := (steklov_dilation_continuous c s).measurable
  have hpre : D⊆steklovDilation c s ⁻¹' D := by
    intro z hz
    exact H' (mem_image_of_mem _ hz)
  change Measure.map (steklovDilation c s) (volume.restrict D) ≤
    ENNReal.ofReal (s^2)⁻¹ • (volume.restrict D)
  calc
    _ ≤ Measure.map (steklovDilation c s) (volume.restrict (steklovDilation c s ⁻¹' D)):=
      Measure.map_mono (Measure.restrict_mono hpre le_rfl) hme
    _ = (Measure.map (steklovDilation c s) volume).restrict D :=
      (Measure.restrict_map hme isOpen_interior.measurableSet).symm
    _ = _:=by rw [steklov_dilation_volume c hs,Measure.restrict_smul]

#print axioms steklov_dilation_inward
#print axioms steklov_dilation_volume
#print axioms steklov_dilation_restrict_volume_le
end SharpSteklov
