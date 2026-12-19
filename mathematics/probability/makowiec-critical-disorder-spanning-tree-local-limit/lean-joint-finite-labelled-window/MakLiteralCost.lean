import MakDegreeMoment
import Mathlib.Data.Sym.Sym2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal
namespace MakWindow

noncomputable def cutInd (R x : ℝ) : ℝ := (Iic R).indicator (fun _ => 1) x

theorem cutInd_measurable (R : ℝ) : Measurable (cutInd R) :=
  measurable_const.indicator measurableSet_Iic

theorem scaled_uniform_cutMass (n R : ℝ) (hn : 0<n) (hR : 0≤R) (hRn : R≤n) :
    (∫ x,cutInd R x ∂scaledUniform n) = R/n := by
  unfold scaledUniform cutInd
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0≤1/n)]
  simp only [smul_eq_mul]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have he : Iic R ∩ Ioc (0:ℝ) n = Ioc 0 R := by
    ext x
    simp only [mem_inter_iff,Set.mem_Iic,Set.mem_Ioc]
    exact ⟨fun hx => ⟨hx.2.1,hx.1⟩, fun hx => ⟨hx.2,hx.1,hx.2.trans hRn⟩⟩
  rw [he,integral_const]
  simp [Real.volume_Ioc,hR,div_eq_mul_inv,mul_comm]

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem starEdge_injective (v : V) :
    Function.Injective (fun w : {j : V // j ≠ v} => s(v,w.val)) := by
  intro x y h
  rw [Sym2.mk_eq_mk_iff] at h
  apply Subtype.ext
  rcases h with h|h
  · exact congrArg Prod.snd h
  · exact (y.property (congrArg Prod.fst h).symm).elim

/-- The actual complete-graph star degree uses one independent edge cost for
each distinct other vertex; no artificial independent copies of these costs. -/
noncomputable def completeCutDegree (U : Sym2 V → Ω → ℝ) (R : ℝ)
    (v : V) (ω : Ω) : ℝ :=
  ∑ w : {j : V // j ≠ v}, cutInd R (U s(v,w.val) ω)

theorem completeUniform_degree_moment
    (U : Sym2 V → Ω → ℝ) (R : ℝ) (v : V)
    (hR : 0≤R) (hRn : R≤Fintype.card V)
    (hmeas : ∀ e, Measurable (U e))
    (hind : iIndepFun U μ)
    (hlaw : ∀ e, Measure.map (U e) μ = scaledUniform (Fintype.card V : ℝ)) :
    (∫ ω, completeCutDegree U R v ω ^ 2 ∂μ) ≤ R+R^2 := by
  letI : Nonempty V := ⟨v⟩
  have hn : (0:ℝ)<Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let X : {j : V // j ≠ v} → Ω → ℝ := fun w => cutInd R ∘ U s(v,w.val)
  have hX : ∀ w, Measurable (X w) := fun w => (cutInd_measurable R).comp (hmeas _)
  have hi : iIndepFun X μ := (hind.precomp (starEdge_injective v)).comp _ (fun _ => cutInd_measurable R)
  have hM (w) : (∫ ω, X w ω ∂μ) = R/(Fintype.card V : ℝ) := by
    rw [show X w = fun ω => cutInd R (U s(v,w.val) ω) from rfl,
      ← integral_map (hmeas _).aemeasurable, hlaw]
    · exact scaled_uniform_cutMass _ _ hn hR hRn
    · exact (cutInd_measurable R).aestronglyMeasurable
  have hB (w) (ω) : X w ω = 0 ∨ X w ω = 1 := by
    by_cases h : U s(v,w.val) ω ≤ R <;> simp [X,cutInd,Set.indicator,h]
  have h := finite_degree_second_moment X _ (by positivity : 0≤R/(Fintype.card V : ℝ)) hX hB hi hM
  have hmul : (Fintype.card {j : V // j≠v} : ℝ)*(R/(Fintype.card V : ℝ)) ≤ R := by
    apply (le_of_mul_le_mul_right _ hn)
    rw [mul_assoc, div_mul_cancel₀ _ hn.ne']
    simpa [mul_comm] using mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Fintype.card_le_of_injective (fun w : {j : V // j≠v} => w.val) Subtype.val_injective)) hR
  have hmul0 : 0 ≤ (Fintype.card {j : V // j≠v} : ℝ)*(R/(Fintype.card V : ℝ)) := by positivity
  exact h.trans (add_le_add hmul (pow_le_pow_left₀ hmul0 hmul _))
noncomputable def completeLongIncident (U : Sym2 V → Ω → ℝ) (b R : ℝ)
    (v : V) (ω : Ω) : ℝ :=
  ∑ w : {j : V // j ≠ v}, (Ioi R).indicator (fun x => Real.exp (-b*x)) (U s(v,w.val) ω)

theorem completeUniform_long_incident
    (U : Sym2 V → Ω → ℝ) (b R : ℝ) (v : V)
    (hb : 0<b) (hR : 0≤R)
    (hmeas : ∀ e, Measurable (U e))
    (hlaw : ∀ e, Measure.map (U e) μ = scaledUniform (Fintype.card V : ℝ)) :
    (∫ ω, completeLongIncident U b R v ω ∂μ) ≤ Real.exp (-b*R)/b := by
  letI : Nonempty V := ⟨v⟩
  have hn : (0:ℝ)<Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let f : ℝ → ℝ := (Ioi R).indicator (fun x => Real.exp (-b*x))
  have hfm : Measurable f := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.indicator
    measurableSet_Ioi
  have hf (x : ℝ) : |f x| ≤ 1 := by
    by_cases h : x∈Ioi R
    · have hx : 0≤x := hR.trans (Set.mem_Ioi.mp h).le
      have hneg : -b*x≤0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) hx
      rw [show f x = Real.exp (-b*x) from indicator_of_mem h _,
        abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr hneg
    · simp [f,Set.indicator,h]
  have hi (e : Sym2 V) : Integrable (fun ω => f (U e ω)) μ :=
    (integrable_const (1:ℝ)).mono' (hfm.comp (hmeas e)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hf _)
  unfold completeLongIncident
  change (∫ ω, ∑ w : {j : V // j≠v}, f (U s(v,w.val) ω) ∂μ) ≤ _
  rw [integral_finset_sum _ (fun w _ => hi s(v,w.val))]
  calc
    _ ≤ ∑ _w : {j : V // j≠v}, Real.exp (-b*R)/((Fintype.card V : ℝ)*b) := by
      apply sum_le_sum
      intro w _
      rw [← integral_map (hmeas s(v,w.val)).aemeasurable hfm.aestronglyMeasurable,hlaw]
      exact scaled_uniform_cost_tail _ _ _ hn hb hR
    _ = (Fintype.card {j : V // j≠v} : ℝ)*(Real.exp (-b*R)/((Fintype.card V : ℝ)*b)) := by
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      have hc : (Fintype.card {j : V // j≠v} : ℝ) ≤ (Fintype.card V : ℝ) :=
        Nat.cast_le.mpr (Fintype.card_le_of_injective (fun w : {j : V // j≠v} => w.val) Subtype.val_injective)
      refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
      field_simp

end MakWindow
