import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

open Set Filter
open scoped Topology
namespace ThermalScalar
noncomputable section

def lossDenom (ell r : ℝ) := 1-(1-ell)*r
def lossBase (ell r : ℝ) := ell*r/lossDenom ell r
def lossDiff (ell p q r : ℝ) := (1-ell)+ell*(lossBase ell r)^(q-1)-r^(p-1)
def slopeRatio (ell p q r : ℝ) := ((q-1)/(p-1))*ell^q*r^(q-p)/(lossDenom ell r)^q

theorem lossDenom_pos {ell r : ℝ} (he : 0<ell) (hE : ell≤1) (hr : r≤1) :
    0<lossDenom ell r := by
  unfold lossDenom
  nlinarith [mul_nonneg (sub_nonneg.mpr hE) (sub_nonneg.mpr hr)]

theorem lossBase_mem {ell r : ℝ} (he : 0<ell) (hE : ell≤1) (hr : r∈Icc 0 1) :
    lossBase ell r ∈ Icc 0 1 := by
  have hD := lossDenom_pos he hE hr.2
  exact ⟨div_nonneg (mul_nonneg he.le hr.1) hD.le,
    (div_le_iff₀ hD).2 (by unfold lossDenom; nlinarith [hr.2])⟩

theorem lossBase_pos {ell r : ℝ} (he : 0<ell) (hE : ell≤1) (hr : 0<r) (hR : r≤1) :
    0<lossBase ell r := div_pos (mul_pos he hr) (lossDenom_pos he hE hR)

theorem lossBase_lt_one {ell r : ℝ} (he : 0<ell) (hE : ell≤1) (hr : r<1) :
    lossBase ell r<1 := (div_lt_iff₀ (lossDenom_pos he hE hr.le)).2
      (by unfold lossDenom; nlinarith)

theorem lossBase_continuousOn {ell : ℝ} (he : 0<ell) (hE : ell≤1) :
    ContinuousOn (lossBase ell) (Icc 0 1) := by
  apply ((continuous_const.mul continuous_id).continuousOn).div
    ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn)
  exact fun r hr=>(lossDenom_pos he hE hr.2).ne'

theorem lossDiff_continuousOn {ell p q : ℝ} (he : 0<ell) (hE : ell≤1) (hp : 1<p) (hpq : p<q) :
    ContinuousOn (lossDiff ell p q) (Icc 0 1) := by
  unfold lossDiff
  exact (continuousOn_const.add (continuousOn_const.mul
    ((Real.continuous_rpow_const ((by linarith : 0≤q-1))).comp_continuousOn
      (lossBase_continuousOn he hE)))).sub
    ((Real.continuous_rpow_const ((by linarith : 0≤p-1))).continuousOn)

theorem slopeRatio_continuousOn {ell p q : ℝ} (he : 0<ell) (hE : ell≤1)
    (hp : 1<p) (hpq : p<q) : ContinuousOn (slopeRatio ell p q) (Icc 0 1) := by
  let hD : Continuous (lossDenom ell) := continuous_const.sub (continuous_const.mul continuous_id)
  unfold slopeRatio
  apply ((continuous_const.mul
    (Real.continuous_rpow_const ((by linarith : 0≤q-p)))).continuousOn).div
    ((Real.continuous_rpow_const ((by linarith : 0≤q))).comp hD).continuousOn
  exact fun r hr=>(Real.rpow_pos_of_pos (lossDenom_pos he hE hr.2) q).ne'

theorem slopeRatio_strictMonoOn {ell p q : ℝ} (he : 0<ell) (hE : ell≤1)
    (hp : 1<p) (hpq : p<q) : StrictMonoOn (slopeRatio ell p q) (Icc 0 1) := by
  intro x hx y hy hxy
  have cpos : 0 < ((q-1)/(p-1))*ell^q := mul_pos (div_pos (by linarith) (by linarith))
    (Real.rpow_pos_of_pos he _)
  have hn : x^(q-p)<y^(q-p) := Real.rpow_lt_rpow hx.1 hxy (sub_pos.mpr hpq)
  have hd : (lossDenom ell y)^q ≤ (lossDenom ell x)^q := by
    apply Real.rpow_le_rpow (lossDenom_pos he hE hy.2).le _ (by linarith)
    unfold lossDenom
    nlinarith [mul_nonneg (sub_nonneg.mpr hE) (sub_nonneg.mpr hxy.le)]
  have hdpos : 0 < (lossDenom ell y)^q :=
    Real.rpow_pos_of_pos (lossDenom_pos he hE hy.2) _
  unfold slopeRatio
  calc
    _ ≤ (((q-1)/(p-1))*ell^q*x^(q-p))/(lossDenom ell y)^q :=
      div_le_div_of_nonneg_left (mul_nonneg cpos.le (Real.rpow_nonneg hx.1 _)) hdpos hd
    _ < _ := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hn cpos) hdpos

theorem hasDerivAt_lossBase {ell r : ℝ} (hD : 0<lossDenom ell r) :
    HasDerivAt (lossBase ell) (ell/(lossDenom ell r)^2) r := by
  have hden : HasDerivAt (lossDenom ell) (-(1-ell)) r := by
    simpa [lossDenom] using (hasDerivAt_const r (1:ℝ)).sub ((hasDerivAt_id r).const_mul (1-ell))
  convert ((hasDerivAt_id r).const_mul ell).div hden hD.ne' using 1
  dsimp only [id_eq]
  unfold lossDenom
  ring

theorem hasDerivAt_lossDiff {ell p q r : ℝ} (he : 0<ell) (hE : ell≤1)
    (hp : 1<p) (hr : 0<r) (hR : r≤1) :
    HasDerivAt (lossDiff ell p q) ((p-1)*r^(p-2)*(slopeRatio ell p q r-1)) r := by
  have hD := lossDenom_pos he hE hR
  have hs := lossBase_pos he hE hr hR
  have ha : HasDerivAt (fun r : ℝ=> (lossBase ell r)^(q-1))
      ((q-1)*(lossBase ell r)^(q-2)*(ell/(lossDenom ell r)^2)) r := by
    convert (Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl hs.ne')).comp r
      (hasDerivAt_lossBase hD) using 1 <;> ring_nf
  have hb : HasDerivAt (fun r : ℝ=>r^(p-1)) ((p-1)*r^(p-2)) r := by
    convert Real.hasDerivAt_rpow_const (p:=p-1) (Or.inl hr.ne') using 1 <;> ring_nf
  convert ((hasDerivAt_const r (1-ell)).add (ha.const_mul ell)).sub hb using 1
  have he2 : ell^q = ell^(q-2)*ell^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_add he]
    congr 1 <;> norm_num
  have hr2 : r^(p-2)*r^(q-p)=r^(q-2) := by
    rw [← Real.rpow_add hr]
    congr 1 <;> ring
  have hdq : (lossDenom ell r)^q = (lossDenom ell r)^(q-2)*(lossDenom ell r)^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_add hD]
    congr 1 <;> norm_num
  have hc : p-1≠0 := sub_ne_zero.mpr hp.ne'
  have hdq2 : (lossDenom ell r)^(q-2) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
  have hsb : (lossBase ell r)^(q-2) =
      ell^(q-2)*r^(q-2)/(lossDenom ell r)^(q-2) := by
    unfold lossBase
    rw [Real.div_rpow (mul_nonneg he.le hr.le) hD.le,Real.mul_rpow he.le hr.le]
  rw [slopeRatio,he2,hdq,hsb]
  have hrprod : r^(p-2)*r^(q-p)-r^(q-2)=0 := sub_eq_zero.mpr hr2
  field_simp [hc,hD.ne',hdq2]
  linear_combination ((q-1)*ell^2*ell^(q-2))*hrprod

end
end ThermalScalar
