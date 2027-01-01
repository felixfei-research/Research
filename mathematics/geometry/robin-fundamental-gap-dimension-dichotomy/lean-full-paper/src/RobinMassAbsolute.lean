import RobinSmoothAbsApprox
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]

def absLp {X : Type*} [MeasurableSpace X] (m : Measure X) (u : Lp ℝ 2 m) : Lp ℝ 2 m :=
  (Lp.memLp u).abs.toLp (fun x=>|u x|)

theorem absLp_ae {X : Type*} [MeasurableSpace X] (m : Measure X) (u : Lp ℝ 2 m) :
    (absLp m u : X→ℝ)=ᵐ[m] fun x=>|u x| := (Lp.memLp u).abs.coeFn_toLp

theorem absLp_norm {X : Type*} [MeasurableSpace X] (m : Measure X) (u : Lp ℝ 2 m) :
    ‖absLp m u‖=‖u‖ := by
  apply le_antisymm <;> apply Lp.norm_le_norm_of_ae_le
  · filter_upwards [absLp_ae m u] with x hx
    simp [hx,Real.norm_eq_abs]
  · filter_upwards [absLp_ae m u] with x hx
    simp [hx,Real.norm_eq_abs]

theorem absLp_distance {X : Type*} [MeasurableSpace X] (m : Measure X) (u v : Lp ℝ 2 m) :
    ‖absLp m u-absLp m v‖≤‖u-v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [absLp_ae m u,absLp_ae m v,Lp.coeFn_sub (absLp m u) (absLp m v),Lp.coeFn_sub u v] with x hu hv hsub hsub'
  rw [hsub,hsub',Real.norm_eq_abs,Real.norm_eq_abs,Pi.sub_apply,Pi.sub_apply,hu,hv]
  exact abs_abs_sub_abs_le_abs_sub _ _

theorem absLp_tendsto {X : Type*} [MeasurableSpace X] (m : Measure X)
    {u : ℕ→Lp ℝ 2 m} {v : Lp ℝ 2 m} (h : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n=>absLp m (u n)) atTop (𝓝 (absLp m v)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_iff_norm_sub_tendsto_zero.mp h) (fun _=>norm_nonneg _) (fun n=>absLp_distance m (u n) v)

theorem smooth_abs_mass_distance (K : CenteredRegion dim) {δ : ℝ} (hδ : 0<δ)
    (f : Point dim→ℝ) (hf : ContDiff ℝ 1 f) :
    ‖H1Mass K.region (H1SmoothValue K.region (robinSmoothAbs δ ∘ f) ((robin_smoothAbs_diff hδ).comp hf))-
      absLp (BulkMeasure K.region.carrier) (H1Mass K.region (H1SmoothValue K.region f hf))‖ ≤
      δ*‖((memLp_const (1:ℝ)).toLp (fun _ : Point dim=>1) : BulkL2 K.region.carrier)‖ := by
  let hg := (robin_smoothAbs_diff hδ).comp hf
  let u:=H1Mass K.region (H1SmoothValue K.region f hf)
  let w:=H1Mass K.region (H1SmoothValue K.region (robinSmoothAbs δ ∘ f) hg)
  let o : BulkL2 K.region.carrier := (memLp_const (1:ℝ)).toLp (fun _=>1)
  change ‖w-absLp _ u‖≤δ*‖o‖
  rw [show δ*‖o‖=‖δ • o‖ by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ]]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [H1_smooth_mass_ae K.region _ hg,H1_smooth_mass_ae K.region f hf,
     absLp_ae (BulkMeasure K.region.carrier) u,Lp.coeFn_sub w (absLp _ u),Lp.coeFn_smul δ o,
     (memLp_const (1:ℝ) : MemLp (fun _ : Point dim=>1:Point dim→ℝ) 2 (BulkMeasure K.region.carrier)).coeFn_toLp] with x hw hu ha hsub hs ho
  change w x = (robinSmoothAbs δ ∘ f) x at hw
  change u x = f x at hu
  change o x = 1 at ho
  rw [hsub,hs,Real.norm_eq_abs,Pi.sub_apply,hw,ha,hu,Function.comp_apply,Pi.smul_apply,ho,smul_eq_mul,mul_one,
      Real.norm_eq_abs,abs_of_pos hδ,abs_of_nonpos (sub_nonpos.mpr (robin_smoothAbs_bounds hδ _).2.1)]
  linarith [(robin_smoothAbs_bounds hδ (f x)).2.2]

#print axioms absLp_distance
#print axioms smooth_abs_mass_distance
end RobinFull
