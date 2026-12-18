import CompactTreeSkeleton
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace CompactTreeLocalTimes

def CoveredBy {X : Type*} (path : ℝ→X) (t : ℝ) : Prop :=
  0≤t ∧ path '' Icc 0 t=univ

def coverTime {X : Type*} (path : ℝ→X) : ℝ :=
  sInf {t | CoveredBy path t}

def PositiveAt {X : Type*} (L : ℝ→X→ℝ) (t : ℝ) : Prop :=
  0≤t ∧ ∀ x,0<L t x

def positiveTime {X : Type*} (L : ℝ→X→ℝ) : ℝ :=
  sInf {t | PositiveAt L t}

structure OccupationData {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (path : ℝ→X) (L : ℝ→X→ℝ) : Prop where
  hFull : ∀ U : Set X,IsOpen U→U.Nonempty→0<μ U
  path_continuous : Continuous path
  local_continuous : ∀ t≥0,Continuous (L t)
  occupation : ∀ t≥0,∀ U : Set X,MeasurableSet U →
    (∫⁻ x in U,ENNReal.ofReal (L t x) ∂μ)=volume (Icc 0 t ∩ path ⁻¹' U)

theorem covered_of_positive {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (path : ℝ→X) (L : ℝ→X→ℝ) (h : OccupationData μ path L)
    {t : ℝ} (ht : PositiveAt L t) : CoveredBy path t := by
  refine ⟨ht.1,Set.eq_univ_of_forall ?_⟩
  intro x
  by_contra hx
  let U := (path '' Icc 0 t)ᶜ ∩ {z | L t x/2 < L t z}
  have hU : IsOpen U := ((isCompact_Icc.image h.path_continuous).isClosed.isOpen_compl).inter
    (isOpen_lt continuous_const (h.local_continuous t ht.1))
  have hxU : x∈U := ⟨hx,by change L t x/2<L t x; linarith [ht.2 x]⟩
  have hEmpty : Icc 0 t ∩ path ⁻¹' U=∅ := by
    ext s
    constructor
    · rintro ⟨hs,hp⟩
      exact False.elim (hp.1 ⟨s,hs,rfl⟩)
    · exact False.elim
  have hOcc := h.occupation t ht.1 U hU.measurableSet
  rw [hEmpty,measure_empty] at hOcc
  have hLower : ENNReal.ofReal (L t x/2)*μ U≤∫⁻ y in U,ENNReal.ofReal (L t y) ∂μ := by
    rw [←Measure.restrict_apply_univ (μ:=μ) U,←lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    exact ENNReal.ofReal_le_ofReal (show L t x/2≤L t y from hy.2.le)
  have hpos : 0<ENNReal.ofReal (L t x/2)*μ U :=
    ENNReal.mul_pos ((ENNReal.ofReal_pos.mpr (by linarith [ht.2 x])).ne')
      (h.hFull U hU ⟨x,hxU⟩).ne'
  rw [hOcc] at hLower
  exact (not_lt_of_ge hLower) hpos

theorem zero_ball_precludes_prior_cover {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (path : ℝ→X) (L : ℝ→X→ℝ) (h : OccupationData μ path L)
    {s t : ℝ} (hs : CoveredBy path s) (hst : s<t) (hz : HasZeroBall (L t)) : False := by
  obtain ⟨x,δ,hδ,hzero⟩ := hz
  let U := Metric.ball x δ
  have hU : IsOpen U := Metric.isOpen_ball
  have hx : x∈path '' Icc 0 s := by rw [hs.2]; exact mem_univ _
  obtain ⟨r,hr,rfl⟩ := hx
  have hOpen : IsOpen (path ⁻¹' U) := h.path_continuous.isOpen_preimage _ hU
  have hrU : r∈path ⁻¹' U := Metric.mem_ball_self hδ
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hOpen r hrU
  let b := min (r+ε) t
  have hrb : r<b := lt_min (by linarith) (hr.2.trans_lt hst)
  have hSmall : Ioo r b ⊆ Icc 0 t ∩ path ⁻¹' U := by
    intro q hq
    have hk : q<t := hq.2.trans_le (min_le_right _ _)
    have hqr : r<q := hq.1
    refine ⟨⟨hr.1.trans hqr.le,hk.le⟩,hball ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hqr)]
    have hh := hq.2.trans_le (min_le_left _ _)
    linarith
  have hpos : 0<volume (Icc 0 t ∩ path ⁻¹' U) :=
    (show 0<volume (Ioo r b) by rw [Real.volume_Ioo,ENNReal.ofReal_pos]; linarith).trans_le
      (measure_mono hSmall)
  have hOcc := h.occupation t (hs.1.trans hst.le) U hU.measurableSet
  have hInt : (∫⁻ y in U,ENNReal.ofReal (L t y) ∂μ)=0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    simp [hzero y hy]
  rw [hInt] at hOcc
  exact hpos.ne' hOcc.symm

theorem cover_time_from_shifted_dichotomy {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (path : ℝ→X) (L : ℝ→X→ℝ) (h : OccupationData μ path L)
    (hFin : ∃ t,PositiveAt L t)
    (shift : ℕ→ℕ→ℝ) (lim : ℕ→ℝ)
    (hShift : ∀ k n,0≤shift k n ∧ ((∀ x,0<L (shift k n) x) ∨ HasZeroBall (L (shift k n))))
    (hStopLim : ∀ k,Tendsto (shift k) atTop (𝓝 (lim k)))
    (hStrict : ∀ k,coverTime path<lim k)
    (hCoverLim : Tendsto lim atTop (𝓝 (coverTime path))) :
    coverTime path=positiveTime L := by
  have hNonempty : {t | PositiveAt L t}.Nonempty := hFin
  have hCoveredNonempty : {t | CoveredBy path t}.Nonempty := by
    obtain ⟨t,ht⟩ := hFin
    exact ⟨t,covered_of_positive μ path L h ht⟩
  have hBdd : BddBelow {t | CoveredBy path t} := ⟨0,fun t ht=>ht.1⟩
  have hPosBdd : BddBelow {t | PositiveAt L t} := ⟨0,fun t ht=>ht.1⟩
  have h₁ : coverTime path≤positiveTime L := by
    apply le_csInf hNonempty
    intro t ht
    exact csInf_le hBdd (covered_of_positive μ path L h ht)
  have hAtmost (k : ℕ) : positiveTime L≤lim k := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (hStopLim k)
    have he := (hStopLim k).eventually_const_lt (hStrict k)
    filter_upwards [he] with n hn
    obtain ⟨h0,hA|hZ⟩ := hShift k n
    · exact csInf_le hPosBdd ⟨h0,hA⟩
    · obtain ⟨s,hs,hst⟩ := exists_lt_of_csInf_lt hCoveredNonempty hn
      exact False.elim (zero_ball_precludes_prior_cover μ path L h hs hst hZ)
  exact le_antisymm h₁ (le_of_tendsto_of_tendsto' tendsto_const_nhds hCoverLim hAtmost)

#print axioms cover_time_from_shifted_dichotomy
end CompactTreeLocalTimes
