import BaurPunctureGraphLimit
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace BaurAnnulus
set_option maxHeartbeats 1800000

def BaurPuncturedDiskFunction (B β:ℝ) (f:ℂ→ℂ) : Prop :=
  ContDiff ℝ (↑(⊤:ℕ∞)) f ∧ HasCompactSupport f ∧
  ∃ a b:ℝ,0<a ∧ a≤b ∧ b<β ∧
    (∀ z:ℂ,‖z‖≤actualRadius B a→f z=0) ∧
    (∀ z:ℂ,actualRadius B b≤‖z‖→f z=0)

def baurPuncturedDiskCore (B β:ℝ) : Set BaurPlaneAmbient :=
  {z | ∃ f:ℂ→ℂ,BaurPuncturedDiskFunction B β f ∧ baurMagGraph B f=z}

theorem baur_radius_strict (B:ℝ) (hB:0<B) {a b:ℝ} (ha:0≤a) (hab:a<b):
    actualRadius B a<actualRadius B b := by
  unfold actualRadius
  apply Real.sqrt_lt_sqrt (by positivity)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab (by norm_num)) hB

theorem baur_disk_smooth_outer_gap (B:ℝ) (hB:0<B) {β:ℝ} (hβ:0<β)
    {f:ℂ→ℂ} (h:BaurSmoothDirichlet (actualGeneralDiskDomain B β) f):
    ∃ b:ℝ,0<b ∧ b<β ∧ ∀ z:ℂ,actualRadius B b≤‖z‖→f z=0 := by
  rcases Set.eq_empty_or_nonempty (tsupport f) with he|he
  · refine ⟨β/2,by linarith,by linarith,?_⟩
    intro z hz
    exact image_eq_zero_of_notMem_tsupport (by rw [he];exact notMem_empty _)
  · obtain ⟨z,hz,hmax⟩:=h.2.1.isCompact.exists_isMaxOn he (continuous_norm.continuousOn)
    have hzn:‖z‖<actualRadius B β := by simpa [actualGeneralDiskDomain,Metric.mem_ball,dist_zero_right] using h.2.2 hz
    have hX:actualX B ‖z‖<β := by
      have H : ‖z‖^2 < (actualRadius B β)^2 := by
        nlinarith [mul_pos (sub_pos.mpr hzn) (show 0<actualRadius B β+‖z‖ from add_pos_of_pos_of_nonneg (actual_radius_positive B β hB hβ) (norm_nonneg _))]
      have H2 := Real.sq_sqrt (show 0≤2*β/B by positivity)
      unfold actualRadius at H
      rw [H2] at H
      unfold actualX
      have H3: B*‖z‖^2<B*(2*β/B):=mul_lt_mul_of_pos_left H hB
      have H4:B*(2*β/B)=2*β:=by field_simp
      rw [H4] at H3
      linarith
    let b:=(actualX B ‖z‖+β)/2
    have hX0:0≤actualX B ‖z‖:=by unfold actualX;positivity
    have hb0:0<b:=by dsimp [b];linarith
    have hbβ:b<β:=by dsimp [b];linarith
    have hRb:‖z‖<actualRadius B b:=by
      rw [←baur_radius_X B hB (norm_nonneg z)]
      exact baur_radius_strict B hB hX0 (by dsimp [b];linarith)
    refine ⟨b,hb0,hbβ,?_⟩
    intro w hw
    apply image_eq_zero_of_notMem_tsupport
    intro hw'
    exact (not_lt_of_ge hw) ((hmax hw').trans_lt hRb)

theorem baur_punctured_disk_in_core (B:ℝ) (hB:0<B) {β:ℝ} (hβ:0<β) {f:ℂ→ℂ}
    (h:BaurPuncturedDiskFunction B β f):
    BaurSmoothDirichlet (actualGeneralDiskDomain B β) f := by
  obtain ⟨a,b,ha,hab,hb,hL,hR⟩:=h.2.2
  have hsupport:Function.support f⊆Metric.closedBall 0 (actualRadius B b) := by
    intro z hz
    by_contra H
    have H':actualRadius B b<‖z‖:=by simpa [Metric.mem_closedBall,dist_zero_right] using H
    exact hz (hR z H'.le)
  have hts:tsupport f⊆Metric.closedBall 0 (actualRadius B b):=closure_minimal hsupport Metric.isClosed_closedBall
  refine ⟨h.1,h.2.1,hts.trans ?_⟩
  intro z hz
  have H:‖z‖≤actualRadius B b:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
  have H':actualRadius B b<actualRadius B β:=baur_radius_strict B hB (ha.le.trans hab) hb
  simpa [actualGeneralDiskDomain,Metric.mem_ball,dist_zero_right] using H.trans_lt H'

theorem baur_punctured_disk_approximant (B:ℝ) (hB:0<B) {β:ℝ} (hβ:0<β) {f:ℂ→ℂ}
    (h:BaurSmoothDirichlet (actualGeneralDiskDomain B β) f) (n:ℕ):
    BaurPuncturedDiskFunction B β (baurPunctured n f) := by
  obtain ⟨b,hb,hbβ,hR⟩:=baur_disk_smooth_outer_gap B hB hβ h
  let r:=Real.exp (-2*baurPunctureTime n)
  have hr:0<r:=Real.exp_pos _
  have hx:0<actualX B r:=by unfold actualX;positivity
  let a:=min (actualX B r) b/2
  have ha:0<a:=by dsimp [a];positivity
  have hab:a≤b:=by
    have H:=min_le_right (actualX B r) b
    dsimp [a];linarith
  have har:a≤actualX B r:=by
    have H:=min_le_left (actualX B r) b
    dsimp [a];linarith
  have hRa:actualRadius B a≤r:=by
    rw [←baur_radius_X B hB hr.le]
    exact actual_radius_monotone B hB har
  refine ⟨baur_punctured_smooth h.1 n,baur_punctured_compact h.2.1 n,a,b,ha,hab,hbβ,?_,?_⟩
  · intro z hz
    exact baur_punctured_zero_inner n f (hz.trans hRa)
  · intro z hz
    simp [baurPunctured,hR z hz]

theorem baur_disk_punctured_closure_eq (B:ℝ) (hB:0<B) {β:ℝ} (hβ:0<β):
    closure (baurPuncturedDiskCore B β)=baurMagH10 B (actualGeneralDiskDomain B β) := by
  apply le_antisymm
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨f,hf,rfl⟩
    exact subset_closure ⟨f,baur_punctured_disk_in_core B hB hβ hf,rfl⟩
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨f,hf,rfl⟩
    apply mem_closure_iff_seq_limit.mpr
    exact ⟨fun n=>baurMagGraph B (baurPunctured n f),
      fun n=>⟨_,baur_punctured_disk_approximant B hB hβ hf n,rfl⟩,
      baur_mag_puncture_graph_limit hf.1 hf.2.1 B⟩

#print axioms baur_disk_smooth_outer_gap
#print axioms baur_punctured_disk_approximant
#print axioms baur_disk_punctured_closure_eq
end BaurAnnulus
