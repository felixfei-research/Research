import CircleKinematics
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.Order.ToIntervalMod

open Real Set Function
open scoped ContDiff
noncomputable section
namespace VirasoroCircleLift

theorem uniform_positive_closed_periodic {J : ℝ × ℝ → ℝ} (hJ : Continuous J)
    {T : ℝ} (hT : 0 < T)
    (hp : ∀ t ∈ Icc 0 T, ∀ x, 0 < J (t,x))
    (hper : ∀ t ∈ Icc 0 T, Periodic (fun x => J (t,x)) turn) :
    ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Icc 0 T, ∀ x, m ≤ J (t,x) := by
  have hturn : 0 < turn := mul_pos (by norm_num) Real.pi_pos
  let Q : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc 0 turn
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hh : ((0:ℝ),(0:ℝ)) ∈ Q := ⟨⟨le_rfl,hT.le⟩,⟨le_rfl,hturn.le⟩⟩
  obtain ⟨p,hpQ,hm⟩ := hQ.exists_isMinOn ⟨_,hh⟩ hJ.continuousOn
  refine ⟨J p,hp p.1 hpQ.1 _,fun t ht x => ?_⟩
  let y := toIcoMod hturn 0 x
  have hy : y ∈ Icc 0 turn := by
    simpa [y] using Ico_subset_Icc_self (toIcoMod_mem_Ico hturn 0 x)
  have hEQ : J (t,x) = J (t,y) := by
    have H := (hper t ht).zsmul (toIcoDiv hturn 0 x) y
    exact (congrArg (fun z => J (t,z)) (toIcoMod_add_toIcoDiv_zsmul hturn 0 x)).symm.trans H
  rw [hEQ]
  exact hm (show (t,y) ∈ Q from ⟨ht,hy⟩)

def smoothFloor (m r : ℝ) : ℝ :=
  let w := smoothTransition (2*r/m-1)
  w*r+(1-w)*m

theorem smoothFloor_contDiff (m : ℝ) : ContDiff ℝ ∞ (smoothFloor m) := by
  have hw : ContDiff ℝ ∞ (fun r : ℝ => smoothTransition (2*r/m-1)) :=
    smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).div_const m).sub contDiff_const)
  exact (hw.mul contDiff_id).add ((contDiff_const.sub hw).mul contDiff_const)

theorem smoothFloor_pos {m : ℝ} (hm : 0 < m) (r : ℝ) : 0 < smoothFloor m r := by
  by_cases h : r ≤ m/2
  · have W : 2*r/m-1 ≤ 0 := by
      rw [sub_nonpos,div_le_iff₀ hm]; linarith
    simp [smoothFloor,smoothTransition.zero_of_nonpos W,hm]
  · have R : 0 < r := by linarith
    have W : 0 < smoothTransition (2*r/m-1) := by
      apply smoothTransition.pos_of_pos
      rw [sub_pos,lt_div_iff₀ hm]; linarith
    exact add_pos_of_pos_of_nonneg (mul_pos W R)
      (mul_nonneg (sub_nonneg.mpr (smoothTransition.le_one _)) hm.le)

theorem smoothFloor_eq {m : ℝ} (hm : 0<m) {r : ℝ} (hr : m≤r) : smoothFloor m r = r := by
  have W : 1 ≤ 2*r/m-1 := by
    have H : (2:ℝ) ≤ 2*r/m := (le_div_iff₀ hm).mpr (by linarith)
    linarith
  simp [smoothFloor,smoothTransition.one_of_one_le W]

theorem closed_periodic_log_extension {J : ℝ × ℝ → ℝ} (hJ : ContDiff ℝ ∞ J)
    {T : ℝ} (hT : 0 < T)
    (hp : ∀ t ∈ Icc 0 T, ∀ x, 0 < J (t,x))
    (hper : ∀ t ∈ Icc 0 T, Periodic (fun x => J (t,x)) turn) :
    ∃ L : ℝ × ℝ → ℝ, ContDiff ℝ ∞ L ∧
      ∀ t ∈ Icc 0 T, ∀ x, L (t,x) = Real.log (J (t,x)) := by
  obtain ⟨m,hm,hmin⟩ := uniform_positive_closed_periodic hJ.continuous hT hp hper
  exact ⟨fun q => log (smoothFloor m (J q)),
    ((smoothFloor_contDiff m).comp hJ).log (fun q => (smoothFloor_pos hm _).ne'),
    fun t ht x => congrArg log (smoothFloor_eq hm (hmin t ht x))⟩

#print axioms closed_periodic_log_extension
end VirasoroCircleLift
