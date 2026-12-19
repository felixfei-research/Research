import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

open MeasureTheory Set Metric Filter Topology
open scoped Topology

noncomputable section
namespace RobinCapsule

abbrev CrossSection (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))

def halfUnitBall (d : ℕ) : Set (CrossSection d × ℝ) :=
  {z | 0<z.2 ∧ ‖z.1‖^2 + z.2^2 < 1}

def halfHeight {d : ℕ} (y : CrossSection d) : ℝ :=
  Real.sqrt (1 - ‖y‖^2)

theorem halfBall_open (d : ℕ) : IsOpen (halfUnitBall d) := by
  change IsOpen ({z : CrossSection d × ℝ | 0<z.2} ∩ {z | ‖z.1‖^2+z.2^2<1})
  refine (isOpen_lt continuous_const continuous_snd).inter ?_
  exact isOpen_lt (show Continuous (fun z : CrossSection d × ℝ => ‖z.1‖^2+z.2^2) from by fun_prop)
    continuous_const

theorem halfBall_vertical_slice {d : ℕ} (y : CrossSection d) :
    {x : ℝ | (y,x) ∈ halfUnitBall d} = Ioo 0 (halfHeight y) := by
  ext x
  change (0<x ∧ ‖y‖^2+x^2<1) ↔ (0<x ∧ x<halfHeight y)
  constructor
  · rintro ⟨hx,hy⟩
    refine ⟨hx,?_⟩
    exact (Real.lt_sqrt hx.le).mpr (by linarith)
  · rintro ⟨hx,hy⟩
    unfold halfHeight at hy
    have hh := (Real.lt_sqrt hx.le).mp hy
    exact ⟨hx,by linarith⟩

def omegaCross (d : ℕ) : ℝ :=
  (volume : Measure (CrossSection d)).real (ball 0 1)

def capBulk (d : ℕ) : ℝ :=
  (volume : Measure (CrossSection d × ℝ)).real (halfUnitBall d)

theorem height_le_one {d : ℕ} (y : CrossSection d) : halfHeight y≤1 := by
  unfold halfHeight
  exact (Real.sqrt_le_iff).2 ⟨zero_le_one,by nlinarith⟩

theorem height_vanishes_outside {d : ℕ} {y : CrossSection d} (hy : y ∉ ball 0 1) :
    halfHeight y=0 := by
  have hy' : 1≤‖y‖ := by simpa [mem_ball,dist_zero_right,not_lt] using hy
  exact Real.sqrt_eq_zero_of_nonpos (by nlinarith)

theorem cap_bulk_measure_slice (d : ℕ) :
    (volume : Measure (CrossSection d × ℝ)) (halfUnitBall d) =
      ∫⁻ y : CrossSection d, ENNReal.ofReal (halfHeight y) := by
  change ((volume : Measure (CrossSection d)).prod volume) (halfUnitBall d) = _
  rw [Measure.prod_apply (halfBall_open d).measurableSet]
  apply lintegral_congr
  intro y
  change volume {x : ℝ | (y,x) ∈ halfUnitBall d} = _
  rw [halfBall_vertical_slice]
  simp [Real.volume_Ioo]


theorem cross_ball_fin (d : ℕ) : volume (ball (0 : CrossSection d) 1) ≠ ⊤ := by
  exact (measure_ball_lt_top (μ := (volume : Measure (CrossSection d))) (x := 0) (r := 1)).ne

theorem height_integrable_ball (d : ℕ) :
    IntegrableOn (halfHeight (d := d)) (ball 0 1) := by
  letI : IsFiniteMeasure ((volume : Measure (CrossSection d)).restrict (ball 0 1)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using (cross_ball_fin d).lt_top⟩
  apply (integrable_const (1 : ℝ)).mono'
  · exact (show Continuous (halfHeight (d := d)) by unfold halfHeight; fun_prop).aestronglyMeasurable
  · apply ae_of_all
    intro y
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤halfHeight y from Real.sqrt_nonneg _)]
    exact height_le_one y

theorem cap_bulk_real_slice (d : ℕ) :
    capBulk d = ∫ y in ball (0 : CrossSection d) 1, halfHeight y := by
  unfold capBulk Measure.real
  rw [cap_bulk_measure_slice]
  have heq : (fun y : CrossSection d => ENNReal.ofReal (halfHeight y)) =
      (ball (0 : CrossSection d) 1).indicator (fun y => ENNReal.ofReal (halfHeight y)) := by
    funext y
    by_cases h : y∈ball (0 : CrossSection d) 1
    · simp [h]
    · simp [h,height_vanishes_outside h]
  rw [heq,lintegral_indicator measurableSet_ball]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun y => Real.sqrt_nonneg _))
    (height_integrable_ball d).aestronglyMeasurable).symm

theorem cap_bulk_pos (d : ℕ) : 0<capBulk d := by
  have hh : (halfUnitBall d).Nonempty := ⟨(0,(1:ℝ)/2),by norm_num [halfUnitBall]⟩
  have hpos := (halfBall_open d).measure_pos volume hh
  have hfin : (volume : Measure (CrossSection d × ℝ)) (halfUnitBall d) ≠ ⊤ := by
    have hsub : halfUnitBall d ⊆ ball 0 1 := by
      intro z hz
      change 0<z.2 ∧ ‖z.1‖^2+z.2^2<1 at hz
      rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,abs_of_pos hz.1]
      constructor
      · nlinarith [norm_nonneg z.1, sq_nonneg z.2]
      · nlinarith [sq_nonneg ‖z.1‖]
    exact ((measure_mono hsub).trans_lt measure_ball_lt_top).ne
  exact ENNReal.toReal_pos hpos.ne' hfin

theorem height_lt_one_of_nonzero {d : ℕ} {y : CrossSection d} (hy : y≠0) :
    halfHeight y<1 := by
  unfold halfHeight
  by_cases hh : 0≤1-‖y‖^2
  · exact (Real.sqrt_lt hh zero_le_one).mpr
      (by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hy)])
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hh)]
    exact zero_lt_one

theorem cap_bulk_lt_cross_volume (d : ℕ) : capBulk d < omegaCross d := by
  let B := ball (0 : CrossSection d) 1
  let O := B \ {(0 : CrossSection d)}
  let μ : Measure (CrossSection d) := volume.restrict B
  letI : IsFiniteMeasure μ :=
    ⟨by simpa only [μ,B,Measure.restrict_apply_univ] using (cross_ball_fin d).lt_top⟩
  have hOopen : IsOpen O := isOpen_ball.sdiff isClosed_singleton
  have hOne : O.Nonempty := by
    let y : CrossSection d := EuclideanSpace.single 0 (1/2:ℝ)
    have hnorm : ‖y‖=1/2 := by simp [y]
    refine ⟨y,?_⟩
    change y ∈ B ∧ y ∉ {(0 : CrossSection d)}
    rw [show y ∈ B ↔ ‖y‖<1 by simp [B,mem_ball,dist_zero_right],hnorm]
    constructor
    · norm_num
    · intro hz
      have hz' : y=0 := hz
      rw [hz',norm_zero] at hnorm
      norm_num at hnorm
  have hOpos : 0<μ O := by
    rw [Measure.restrict_apply hOopen.measurableSet,inter_eq_left.mpr (diff_subset : O⊆B)]
    exact hOopen.measure_pos _ hOne
  let g := fun y : CrossSection d => 1-halfHeight y
  have hgi : Integrable g μ := (integrable_const _).sub (height_integrable_ball d)
  have hge y : 0≤g y := sub_nonneg.mpr (height_le_one y)
  have hw : 0<∫ y, g y ∂μ := by
    apply (integral_pos_iff_support_of_nonneg hge hgi).mpr
    apply hOpos.trans_le (measure_mono ?_)
    intro y hy
    exact (sub_pos.mpr (height_lt_one_of_nonzero hy.2)).ne'
  have hf := integral_sub (integrable_const 1) (height_integrable_ball d)
  unfold g at hw
  change _ at hf
  rw [hf,integral_const,smul_eq_mul,mul_one] at hw
  have hμ : μ.real univ = omegaCross d := by simp [μ,B,omegaCross,Measure.real]
  rw [hμ,←cap_bulk_real_slice] at hw
  linarith

#print axioms cap_bulk_lt_cross_volume

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin (d+2))

def fullUnitRegion (d : ℕ) : Set (CrossSection d × ℝ) :=
  {z | ‖z.1‖^2 + z.2^2 < 1}

def volumeBall (d : ℕ) : ℝ :=
  (volume : Measure (Ambient d)).real (ball 0 1)

def splitCoordinates (d : ℕ) : Ambient d ≃ᵐ ℝ × CrossSection d :=
  (EuclideanSpace.measurableEquiv (Fin (d+2))).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+2) => ℝ) 0).trans
      (MeasurableEquiv.refl ℝ |>.prodCongr (EuclideanSpace.measurableEquiv (Fin (d+1))).symm))

theorem splitCoordinates_preserves (d : ℕ) :
    MeasurePreserving (splitCoordinates d) := by
  unfold splitCoordinates
  exact ((MeasurePreserving.id volume).prod
    ((EuclideanSpace.volume_preserving_measurableEquiv (Fin (d+1))).symm _)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (d+2) => ℝ) 0).comp
      (EuclideanSpace.volume_preserving_measurableEquiv (Fin (d+2))))

theorem splitCoordinates_norm (d : ℕ) (x : Ambient d) :
    ‖(splitCoordinates d x).2‖^2+(splitCoordinates d x).1^2=‖x‖^2 := by
  have hf : (splitCoordinates d x).1 = x 0 := rfl
  have hs (i : Fin (d+1)) : (splitCoordinates d x).2 i = x i.succ := by
    change x ((0 : Fin (d+2)).succAbove i) = x i.succ
    rw [Fin.succAbove_zero]
  simp only [EuclideanSpace.norm_sq_eq,hf,hs,Real.norm_eq_abs,sq_abs]
  rw [Fin.sum_univ_succ (fun i : Fin (d+2) => (x i)^2)]
  ring

theorem fullBall_vertical_slice {d : ℕ} (y : CrossSection d) :
    {x : ℝ | (y,x) ∈ fullUnitRegion d} = Ioo (-halfHeight y) (halfHeight y) := by
  ext x
  change ‖y‖^2+x^2<1 ↔ (-halfHeight y<x ∧ x<halfHeight y)
  rw [← abs_lt,halfHeight]
  constructor
  · intro hx
    exact (Real.lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; linarith)
  · intro hx
    have hh := (Real.lt_sqrt (abs_nonneg _)).mp hx
    rw [sq_abs] at hh
    linarith

theorem fullUnitRegion_open (d : ℕ) : IsOpen (fullUnitRegion d) := by
  exact isOpen_lt (show Continuous (fun z : CrossSection d × ℝ => ‖z.1‖^2+z.2^2) from by fun_prop)
    continuous_const

theorem fullBall_measure_twice_half (d : ℕ) :
    volume (fullUnitRegion d) = 2 * volume (halfUnitBall d) := by
  rw [cap_bulk_measure_slice]
  change ((volume : Measure (CrossSection d)).prod volume) (fullUnitRegion d) = _
  rw [Measure.prod_apply (fullUnitRegion_open d).measurableSet, ← lintegral_const_mul'' _ ((by unfold halfHeight; fun_prop : Measurable (fun y : CrossSection d =>
      ENNReal.ofReal (halfHeight y))).aemeasurable)]
  · apply lintegral_congr
    intro y
    change volume {x : ℝ | (y,x) ∈ fullUnitRegion d} = _
    rw [fullBall_vertical_slice, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
      ENNReal.ofReal_mul (by positivity)]
    norm_num

theorem cap_bulk_half_unit_volume (d : ℕ) : capBulk d = volumeBall d / 2 := by
  let e := (splitCoordinates d).trans (MeasurableEquiv.prodComm : (ℝ × CrossSection d) ≃ᵐ _)
  have hP : MeasurePreserving e :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (CrossSection d)))).comp (splitCoordinates_preserves d)
  have hS : e ⁻¹' fullUnitRegion d = ball 0 1 := by
    ext x
    change ‖(splitCoordinates d x).2‖^2+(splitCoordinates d x).1^2<1 ↔ x∈ball 0 1
    rw [splitCoordinates_norm, mem_ball,dist_zero_right]
    exact ⟨fun h => by nlinarith [norm_nonneg x],fun h => by nlinarith [norm_nonneg x]⟩
  have heq := hP.measure_preimage (fullUnitRegion_open d).measurableSet.nullMeasurableSet
  rw [hS,fullBall_measure_twice_half] at heq
  unfold capBulk volumeBall Measure.real
  rw [heq,ENNReal.toReal_mul]
  norm_num

/-- Effective endpoint parameter from the curved/flat cap mass subtraction. -/
def betaStar (d : ℕ) (β : ℝ) : ℝ := β*capBulk d/omegaCross d

theorem effective_parameter_smaller {d : ℕ} {β : ℝ} (hβ : 0<β) :
    0<betaStar d β ∧ betaStar d β<β ∧ betaStar d β=β*volumeBall d/(2*omegaCross d) := by
  have hC := cap_bulk_pos d
  have hW := cap_bulk_lt_cross_volume d
  have hω := hC.trans hW
  refine ⟨div_pos (mul_pos hβ hC) hω, (div_lt_iff₀ hω).mpr (mul_lt_mul_of_pos_left hW hβ),?_⟩
  unfold betaStar
  rw [cap_bulk_half_unit_volume]
  field_simp

#print axioms effective_parameter_smaller
end RobinCapsule
