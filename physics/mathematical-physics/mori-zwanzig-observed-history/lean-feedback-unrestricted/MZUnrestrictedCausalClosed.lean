import MZUnrestrictedL2Dominated
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace MZFeedbackUnrestricted

variable {E : Type*} [NormedAddCommGroup E]
local notation "L2" => MeasureTheory.Lp E 2 (MeasureTheory.volume : Measure ℝ)

def restrictL2 (s : Set ℝ) (hs : MeasurableSet s) (p : L2) : L2 :=
  ((Lp.memLp p).indicator hs).toLp (s.indicator p)

theorem restrictL2_ae (s : Set ℝ) (hs : MeasurableSet s) (p : L2) :
    restrictL2 s hs p =ᵐ[volume] s.indicator p :=
  ((Lp.memLp p).indicator hs).coeFn_toLp

theorem restrictL2_lipschitz (s : Set ℝ) (hs : MeasurableSet s) : LipschitzWith 1 (restrictL2 s hs : L2 → L2) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (restrictL2 s hs p) (restrictL2 s hs q),
    Lp.coeFn_sub p q, restrictL2_ae s hs p, restrictL2_ae s hs q] with t h1 h2 h3 h4
  simp only [Pi.sub_apply] at h1 h2
  rw [h1,h2,h3,h4]
  by_cases ht : t∈s <;> simp [ht]

def Causal (p : L2) : Prop := ∀ᵐ t : ℝ ∂volume, t < 0 → p t=0

theorem causal_iff_restrict (p : L2) :
    Causal p ↔ restrictL2 (Iio 0) measurableSet_Iio p=0 := by
  constructor
  · intro h
    apply Lp.ext
    filter_upwards [h, restrictL2_ae (Iio 0) measurableSet_Iio p, Lp.coeFn_zero (E:=E) (p:=2) (μ:=volume)] with t ht hp hz
    rw [hp,hz]
    by_cases ht' : t<0
    · simpa [show t ∈ Iio (0:ℝ) from ht'] using ht ht'
    · simp [show t ∉ Iio (0:ℝ) from ht']
  · intro h
    have he := restrictL2_ae (Iio 0) measurableSet_Iio p
    rw [h] at he
    filter_upwards [he, Lp.coeFn_zero (E:=E) (p:=2) (μ:=volume)] with t he hz ht
    rw [indicator_of_mem (show t ∈ Iio (0:ℝ) from ht)] at he
    exact he.symm.trans hz

theorem isClosed_causal : IsClosed {p : L2 | Causal p} := by
  have h : {p : L2 | Causal p} = {p : L2 | restrictL2 (Iio 0) measurableSet_Iio p=0} :=
    Set.ext (fun p => causal_iff_restrict p)
  rw [h]
  exact isClosed_eq (restrictL2_lipschitz (E:=E) (Iio 0) measurableSet_Iio).continuous continuous_const

#print axioms isClosed_causal
end MZFeedbackUnrestricted
