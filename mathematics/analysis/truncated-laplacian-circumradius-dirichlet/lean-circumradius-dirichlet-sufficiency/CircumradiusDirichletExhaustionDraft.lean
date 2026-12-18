import CircumradiusActualViscosityEigenvalue
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def gaugeExhaustionParameter (n : ℕ) : ℝ := ((n:ℝ)+2)⁻¹

def gaugeExhaustion (Ω : Set E) (n : ℕ) : Set E :=
  {x | gauge Ω x ^ 2 + gaugeExhaustionParameter n * ‖x‖^2 <
    (1-gaugeExhaustionParameter n)^2}

theorem gaugeExhaustionParameter_pos (n : ℕ) : 0<gaugeExhaustionParameter n := by
  unfold gaugeExhaustionParameter
  positivity

theorem gaugeExhaustionParameter_lt_one (n : ℕ) : gaugeExhaustionParameter n<1 := by
  unfold gaugeExhaustionParameter
  exact inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem gaugeExhaustionParameter_tendsto : Tendsto gaugeExhaustionParameter atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem strictConvexOn_scaled_norm_square (ε : ℝ) (hε : 0<ε) :
    StrictConvexOn ℝ (univ : Set E) (fun x=>ε*‖x‖^2) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ hne a b ha hb hab
  change ε*‖a • x+b • y‖^2 < a*(ε*‖x‖^2)+b*(ε*‖y‖^2)
  have he : ‖a • x+b • y‖^2 = a*‖x‖^2+b*‖y‖^2-a*b*‖x-y‖^2 := by
    rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le,real_inner_smul_left,real_inner_smul_right,norm_sub_sq_real]
    linear_combination
      (a*‖x‖^2+b*‖y‖^2)*(hab)
  rw [he]
  have hh : 0<ε*a*b*‖x-y‖^2 := by
    have hh0 := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    positivity
  nlinarith only [hh]

theorem convexOn_gauge_square {Ω : Set E} (hC : Convex ℝ Ω) (h0 : Ω∈𝓝 (0:E)) :
    ConvexOn ℝ (univ : Set E) (fun x=>gauge Ω x^2) := by
  have hab : Absorbent ℝ Ω := absorbent_nhds_zero h0
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hsum
  change gauge Ω (a • x+b • y)^2≤a*gauge Ω x^2+b*gauge Ω y^2
  have hh := gauge_add_le hC hab (a • x) (b • y)
  rw [gauge_smul_of_nonneg ha,gauge_smul_of_nonneg hb,smul_eq_mul,smul_eq_mul] at hh
  refine (pow_le_pow_left₀ (gauge_nonneg _) hh 2).trans ?_
  have hs : 0≤a*b*(gauge Ω x-gauge Ω y)^2 := by positivity
  have hi : a*gauge Ω x^2+b*gauge Ω y^2-(a*gauge Ω x+b*gauge Ω y)^2 =
      a*b*(gauge Ω x-gauge Ω y)^2 := by
    linear_combination -(a*gauge Ω x^2+b*gauge Ω y^2)*hsum
  linarith only [hs,hi]

theorem gaugeExhaustion_open_strict {Ω : Set E} (hO : IsOpen Ω) (hC : Convex ℝ Ω)
    (h0 : (0:E)∈Ω) (n : ℕ) :
    IsOpen (gaugeExhaustion Ω n) ∧ StrictConvex ℝ (gaugeExhaustion Ω n) ∧
      (0:E)∈gaugeExhaustion Ω n ∧ closure (gaugeExhaustion Ω n)⊆Ω := by
  let ε := gaugeExhaustionParameter n
  let F := fun x=>gauge Ω x^2+ε*‖x‖^2
  have hf : Continuous F := ((continuous_gauge hC (hO.mem_nhds h0)).pow 2).add (continuous_const.mul (continuous_norm.pow 2))
  have hε := gaugeExhaustionParameter_pos n
  have hε1 := gaugeExhaustionParameter_lt_one n
  have hstrict' := (strictConvexOn_scaled_norm_square ε hε).add_convexOn (convexOn_gauge_square hC (hO.mem_nhds h0))
  have hstrict : StrictConvexOn ℝ (univ : Set E) F := by
    simpa only [F,Pi.add_apply,add_comm] using hstrict'
  change IsOpen {x | F x<(1-ε)^2} ∧ StrictConvex ℝ {x | F x<(1-ε)^2} ∧
    F 0<(1-ε)^2 ∧ closure {x | F x<(1-ε)^2}⊆Ω
  refine ⟨isOpen_lt hf continuous_const,?_,?_,?_⟩
  · intro x hx y hy hxy a b ha hb hab
    have hx' : F x<(1-ε)^2 := hx
    have hy' : F y<(1-ε)^2 := hy
    have he := hstrict.2 (mem_univ x) (mem_univ y) hxy ha hb hab
    rw [(isOpen_lt hf continuous_const).interior_eq]
    change F (a • x+b • y)<(1-ε)^2
    have hh := add_lt_add (mul_lt_mul_of_pos_left hx' ha) (mul_lt_mul_of_pos_left hy' hb)
    change F (a • x+b • y)<a*F x+b*F y at he
    exact he.trans (by linarith only [hh,congrArg (fun r=>r*(1-ε)^2) hab])
  · simp [F,gauge_zero]
    exact sq_pos_of_pos (sub_pos.mpr hε1)
  · intro x hx
    have hs := closure_minimal (show {x | F x<(1-ε)^2}⊆{x | F x≤(1-ε)^2}
      from fun z hy=>(show F z<(1-ε)^2 from hy).le) (isClosed_le hf continuous_const) hx
    change gauge Ω x^2+ε*‖x‖^2≤(1-ε)^2 at hs
    have hlt : gauge Ω x<1 := by
      have hg := gauge_nonneg (s:=Ω) x
      have hnn : 0≤ε*‖x‖^2 := by positivity
      nlinarith only [hs,hg,hnn,hε,hε1,mul_nonneg hε.le (show 0≤1-ε from sub_nonneg.mpr hε1.le),
        sq_nonneg (gauge Ω x-1)]
    have hEq := gauge_lt_one_eq_self_of_isOpen hC h0 hO
    rw [←hEq]
    exact hlt

set_option maxHeartbeats 650000 in
theorem compact_eventually_in_gaugeExhaustion {Ω K : Set E} (hO : IsOpen Ω) (hC : Convex ℝ Ω)
    (h0 : (0:E)∈Ω) (hK : IsCompact K) (hSub : K⊆Ω) :
    ∀ᶠ n in atTop, K⊆gaugeExhaustion Ω n := by
  rcases K.eq_empty_or_nonempty with hE|hN
  · simp [hE]
  have hc := continuous_gauge hC (hO.mem_nhds h0)
  obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn hN (hc.pow 2).continuousOn
  obtain ⟨y,hy,hmaxN⟩ := hK.exists_isMaxOn hN (continuous_norm.pow 2).continuousOn
  have hg : gauge Ω x<1 := gauge_lt_one_of_mem_of_isOpen hO (hSub hx)
  have hsq : gauge Ω x^2<1 := by
    have h := pow_lt_pow_left₀ hg (gauge_nonneg _) (by norm_num : 2≠0)
    simpa using h
  have h1 : Tendsto (fun n=>gauge Ω x^2+gaugeExhaustionParameter n*‖y‖^2) atTop
      (𝓝 (gauge Ω x^2)) := by
    simpa using tendsto_const_nhds.add (gaugeExhaustionParameter_tendsto.mul_const (‖y‖^2))
  have h2 : Tendsto (fun n=>(1-gaugeExhaustionParameter n)^2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub gaugeExhaustionParameter_tendsto).pow 2
  filter_upwards [h1.eventually_lt h2 hsq] with n hn
  intro z hz
  change gauge Ω z^2+gaugeExhaustionParameter n*‖z‖^2<(1-gaugeExhaustionParameter n)^2
  exact (add_le_add (hmax hz) (mul_le_mul_of_nonneg_left (hmaxN hz) (gaugeExhaustionParameter_pos n).le)).trans_lt hn

#print axioms gaugeExhaustion_open_strict
#print axioms compact_eventually_in_gaugeExhaustion
end
end Circumradius
