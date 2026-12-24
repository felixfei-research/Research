import LiebActualH1LinearCore

/-! The manuscript's normalized nonnegative straight segment in
the actual H¹₀ density-root subspace, with its genuine L²
normalization, never encounters a zero denominator. -/
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {m d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X1" => (Fin 1→E)
local notation "Z" => ActualH1Ambient 0 d ℝ
local notation "R" => ActualDensityState m d
local notation "I" => Set.Icc (0:ℝ) 1

theorem actual_L2_class_norm_squared {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ:Measure X) (v:Lp H 2 μ) :
    ‖v‖^2=∫ x,‖v x‖^2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x=>real_inner_self_eq_norm_sq _)

theorem actual_density_state_positive_norm {Ω : Set E} (a:R Ω) :
    ‖a.1.1‖=Real.sqrt ((m+2:ℕ):ℝ) := by
  have h:=actual_L2_class_norm_squared volume a.1.1
  simp only [Real.norm_eq_abs,sq_abs,a.2.2.2] at h
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt h)

def actualDensitySegmentRaw {Ω : Set E} (a b:R Ω) (t:I) : Z :=
  (1-(t:ℝ)) • a.1+(t:ℝ) • b.1

theorem actual_density_segment_raw_nonnegative {Ω : Set E} (a b:R Ω) (t:I) :
    ∀ᵐ x ∂volume,0≤(actualDensitySegmentRaw a b t).1 x := by
  have he : ∀ᵐ x ∂volume,(actualDensitySegmentRaw a b t).1 x=(1-(t:ℝ))*a.1.1 x+(t:ℝ)*b.1.1 x := by
    filter_upwards [Lp.coeFn_add ((1-(t:ℝ)) • a.1.1) ((t:ℝ) • b.1.1),
      Lp.coeFn_smul (1-(t:ℝ)) a.1.1,Lp.coeFn_smul (t:ℝ) b.1.1] with x hx ha hb
    change (((1-(t:ℝ)) • a.1.1)+((t:ℝ) • b.1.1)) x=_
    rw [hx]
    change (((1-(t:ℝ)) • a.1.1) x)+(((t:ℝ) • b.1.1) x)=_
    rw [ha,hb]
    rfl
  filter_upwards [he,a.2.2.1,b.2.2.1] with x hx ha hb
  rw [hx]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) ha) (mul_nonneg t.2.1 hb)

theorem actual_density_segment_raw_nonzero {Ω : Set E} (a b:R Ω) (t:I) :
    (actualDensitySegmentRaw a b t).1≠0 := by
  intro h
  have he0 : ∀ᵐ x ∂volume,(actualDensitySegmentRaw a b t).1 x=0 := by
    rw [h]
    exact Lp.coeFn_zero ℝ 2 (volume:Measure X1)
  have he : ∀ᵐ x ∂volume,(1-(t:ℝ))*a.1.1 x+(t:ℝ)*b.1.1 x=0 := by
    filter_upwards [he0,Lp.coeFn_add ((1-(t:ℝ)) • a.1.1) ((t:ℝ) • b.1.1),
      Lp.coeFn_smul (1-(t:ℝ)) a.1.1,Lp.coeFn_smul (t:ℝ) b.1.1] with x h0 hx ha hb
    change (((1-(t:ℝ)) • a.1.1)+((t:ℝ) • b.1.1)) x=0 at h0
    rw [hx] at h0
    change (((1-(t:ℝ)) • a.1.1) x)+(((t:ℝ) • b.1.1) x)=0 at h0
    rw [ha,hb] at h0
    exact h0
  have hn : Real.sqrt ((m+2:ℕ):ℝ)≠0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  by_cases ht:(t:ℝ)<1
  · have ha0 : a.1.1=0 := by
      apply Lp.ext
      filter_upwards [he,a.2.2.1,b.2.2.1,Lp.coeFn_zero ℝ 2 (volume:Measure X1)] with x hx ha hb hz
      rw [hz]
      have hM : (t:ℝ)*b.1.1 x≥0 := mul_nonneg t.2.1 hb
      have hN : (1-(t:ℝ))*a.1.1 x≥0 := mul_nonneg (by linarith) ha
      exact (mul_eq_zero.mp (show (1-(t:ℝ))*a.1.1 x=0 by linarith)).resolve_left (by linarith)
    have hnorm:=actual_density_state_positive_norm a
    rw [ha0,norm_zero] at hnorm
    exact hn hnorm.symm
  · have ht1 : (t:ℝ)=1 := le_antisymm t.2.2 (le_of_not_gt ht)
    have hb0 : b.1.1=0 := by
      apply Lp.ext
      filter_upwards [he,Lp.coeFn_zero ℝ 2 (volume:Measure X1)] with x hx hz
      rw [hz]
      simpa only [ht1,sub_self,zero_mul,zero_add,one_mul] using hx
    have hnorm:=actual_density_state_positive_norm b
    rw [hb0,norm_zero] at hnorm
    exact hn hnorm.symm

def actualDensitySegment {Ω : Set E} (a b:R Ω) (t:I) : R Ω := by
  let z:=actualDensitySegmentRaw a b t
  let c:=Real.sqrt ((m+2:ℕ):ℝ)/‖z.1‖
  have hz:=actual_density_segment_raw_nonzero a b t
  have hc:0<c := div_pos (Real.sqrt_pos.mpr (by positivity)) (norm_pos_iff.mpr hz)
  refine ⟨c • z,?_,?_,?_⟩
  · change c • z∈actualH1ZeroSubmodule (H:=ℝ) (actualPhysicalProductDomain 0 Ω)
    apply Submodule.smul_mem
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ a.2.1) (Submodule.smul_mem _ _ b.2.1)
  · filter_upwards [Lp.coeFn_smul c z.1,actual_density_segment_raw_nonnegative a b t] with x hx hy
    change 0≤(c • z.1) x
    rw [hx]
    exact mul_nonneg hc.le hy
  · change (∫ x:X1,((c • z.1) x)^2)=_
    have hm:=actual_L2_class_norm_squared volume (c • z.1)
    simp only [Real.norm_eq_abs,sq_abs,norm_smul,Real.norm_eq_abs,abs_of_pos hc] at hm
    have he : c*‖z.1‖=Real.sqrt ((m+2:ℕ):ℝ) := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)
    exact hm.symm.trans (by rw [he,Real.sq_sqrt (by positivity)])

theorem actual_density_segment_continuous {Ω : Set E} :
    Continuous (fun q:(R Ω×R Ω)×I=>actualDensitySegment q.1.1 q.1.2 q.2) := by
  apply Continuous.subtype_mk
  let z (q:(R Ω×R Ω)×I):Z:=actualDensitySegmentRaw q.1.1 q.1.2 q.2
  have ht : Continuous (fun q:(R Ω×R Ω)×I=>(q.2:ℝ)):=continuous_subtype_val.comp continuous_snd
  have ha : Continuous (fun q:(R Ω×R Ω)×I=>q.1.1.1):=continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hb : Continuous (fun q:(R Ω×R Ω)×I=>q.1.2.1):=continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hz:Continuous z := ((continuous_const.sub ht).smul ha).add (ht.smul hb)
  have hn:Continuous (fun q=>‖(z q).1‖):=(continuous_fst.comp hz).norm
  exact (continuous_const.div hn (fun q=>norm_ne_zero_iff.mpr (actual_density_segment_raw_nonzero q.1.1 q.1.2 q.2))).smul hz

theorem actual_density_segment_left {Ω : Set E} (a b:R Ω) :
    actualDensitySegment a b ⟨0,by norm_num⟩=a := by
  apply Subtype.ext
  change (Real.sqrt ((m+2:ℕ):ℝ)/‖(actualDensitySegmentRaw a b ⟨0,by norm_num⟩).1‖) • actualDensitySegmentRaw a b ⟨0,by norm_num⟩=_
  have he:actualDensitySegmentRaw a b ⟨0,by norm_num⟩=a.1 := by simp [actualDensitySegmentRaw]
  rw [he,actual_density_state_positive_norm a,div_self (ne_of_gt (Real.sqrt_pos.mpr (by positivity))),one_smul]

theorem actual_density_segment_right {Ω : Set E} (a b:R Ω) :
    actualDensitySegment a b ⟨1,by norm_num⟩=b := by
  apply Subtype.ext
  change (Real.sqrt ((m+2:ℕ):ℝ)/‖(actualDensitySegmentRaw a b ⟨1,by norm_num⟩).1‖) • actualDensitySegmentRaw a b ⟨1,by norm_num⟩=_
  have he:actualDensitySegmentRaw a b ⟨1,by norm_num⟩=b.1 := by simp [actualDensitySegmentRaw]
  rw [he,actual_density_state_positive_norm b,div_self (ne_of_gt (Real.sqrt_pos.mpr (by positivity))),one_smul]

theorem actual_density_segment_constant {Ω : Set E} (a:R Ω) (t:I) :
    actualDensitySegment a a t=a := by
  apply Subtype.ext
  change (Real.sqrt ((m+2:ℕ):ℝ)/‖(actualDensitySegmentRaw a a t).1‖) • actualDensitySegmentRaw a a t=_
  have he:actualDensitySegmentRaw a a t=a.1 := by
    unfold actualDensitySegmentRaw
    rw [←add_smul,sub_add_cancel,one_smul]
  rw [he,actual_density_state_positive_norm a,div_self (ne_of_gt (Real.sqrt_pos.mpr (by positivity))),one_smul]

#print axioms actual_L2_class_norm_squared
#print axioms actual_density_state_positive_norm
#print axioms actual_density_segment_raw_nonnegative
#print axioms actual_density_segment_raw_nonzero
#print axioms actual_density_segment_continuous
#print axioms actual_density_segment_left
#print axioms actual_density_segment_right
#print axioms actual_density_segment_constant
end LiebFiniteSpinSewing
