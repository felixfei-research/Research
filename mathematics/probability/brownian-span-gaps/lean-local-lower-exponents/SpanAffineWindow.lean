import SpanLowerCount
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace BrownianSpan

structure SignLagWindow (W F : ℝ→ℝ) (A B dlo dhi ja jb : ℝ) where
  slope : A≠0
  chartUnit : ∀ s∈Ioo dlo dhi,affineLag A B s∈timeUnit
  chartInside : ∀ s∈Ioo dlo dhi,affineLag A B s∈Ioo ja jb
  chartSigns : ∀ s (hs : s∈Ioo dlo dhi),
    (⟨affineLag A B s,chartUnit s hs⟩ : Lag)∈spanSet W ↔ 0≤F s

noncomputable def SignLagWindow.chart {W F A B dlo dhi ja jb}
    (D : SignLagWindow W F A B dlo dhi ja jb) (s : ℝ) (hs : s∈Ioo dlo dhi) : Lag :=
  ⟨affineLag A B s,D.chartUnit s hs⟩

theorem SignLagWindow.chart_strict_phase {W F A B dlo dhi ja jb}
    (D : SignLagWindow W F A B dlo dhi ja jb) (hF : Continuous F) (pos : Bool)
    {s : ℝ} (hs : s∈Ioo dlo dhi) (hS : 0<signChoice pos*F s) :
    D.chart s hs∈phaseSet W pos := by
  cases pos
  · simp only [phaseSet,Bool.false_eq_true,if_false,mem_compl_iff]
    intro h
    have hp := (D.chartSigns s hs).1 h
    simp [signChoice] at hS
    linarith
  · simp only [phaseSet,if_true]
    let r := fun z : Lag => ((z:ℝ)-B)/A
    let U : Set Lag := r ⁻¹' (Ioo dlo dhi ∩ F ⁻¹' Ioi 0)
    have hc : Continuous r := (continuous_subtype_val.sub continuous_const).div_const A
    have ho : IsOpen U := (isOpen_Ioo.inter (isOpen_Ioi.preimage hF)).preimage hc
    have hEq : r (D.chart s hs)=s := by
      unfold r SignLagWindow.chart affineLag
      dsimp
      field_simp [D.slope]
      ring
    have hmem : D.chart s hs∈U := by
      unfold U
      rw [mem_preimage,hEq]
      exact ⟨hs,by simpa [signChoice] using hS⟩
    have hsub : U⊆spanSet W := by
      intro z hz
      have h1 : r z∈Ioo dlo dhi := hz.1
      have h2 : 0≤F (r z) := le_of_lt hz.2
      have h3 := (D.chartSigns (r z) h1).2 h2
      have he : D.chart (r z) h1=z := by
        apply Subtype.ext
        unfold SignLagWindow.chart affineLag r
        dsimp
        field_simp [D.slope]
        ring
      exact he ▸ h3
    exact interior_maximal hsub ho hmem

theorem SignLagWindow.actual_frontier_of_oscillation {W F A B dlo dhi ja jb}
    (D : SignLagWindow W F A B dlo dhi ja jb) (hF : Continuous F)
    {z c γ : ℝ} (hz : z∈Ioo dlo dhi) (h0 : F z=0) (hc : 0<c)
    (hosc : ∀ᶠ n in atTop, oscillatesAt F c γ false n z) :
    D.chart z hz∈frontier (spanSet W) := by
  have hmem : D.chart z hz∈spanSet W := (D.chartSigns z hz).2 h0.ge
  refine ⟨subset_closure hmem,?_⟩
  intro hI
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hI)
  have hs : 0<min (z-dlo) (δ/|A|) :=
    lt_min (sub_pos.2 hz.1) (div_pos hδ (abs_pos.2 D.slope))
  have h_ev := dyadicLength_tendsto_zero.eventually_lt_const hs
  obtain ⟨n,hn,hOsc⟩ := (h_ev.and hosc).exists
  obtain ⟨k,hk,_,hS⟩ := hOsc
  have hdk : dyadicLength k≤dyadicLength n := by
    unfold dyadicLength
    have hk' : (n:ℝ)≤k := by exact_mod_cast hk
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hk') (Real.log_nonneg (by norm_num)))
  let y := z-dyadicLength k
  have hy : y∈Ioo dlo dhi := by
    refine ⟨?_,?_⟩
    · have hn' := hn.trans_le (min_le_left _ _)
      dsimp [y]
      linarith only [hn',hdk]
    · dsimp [y]; linarith only [hz.2,dyadicLength_pos k]
  have hNeg : D.chart y hy∉spanSet W := by
    intro H
    have HP := (D.chartSigns y hy).1 H
    have hs₀ : 0<c*Real.exp (-(k:ℝ)*Real.log 2/2) := mul_pos hc (Real.exp_pos _)
    have hs' : c*Real.exp (-(k:ℝ)*Real.log 2/2) < signChoice false*F y := hS
    simp only [signChoice,Bool.false_eq_true,if_false,neg_one_mul] at hs'
    linarith only [HP,hs₀,hs']
  apply hNeg
  apply interior_subset
  apply hBall
  change dist (affineLag A B y) (affineLag A B z)<δ
  rw [Real.dist_eq,show affineLag A B y-affineLag A B z=A*(y-z) by unfold affineLag; ring,
    abs_mul,show y-z= -dyadicLength k by dsimp [y]; ring,abs_neg,abs_of_pos (dyadicLength_pos k)]
  have hR := ((lt_div_iff₀ (abs_pos.2 D.slope)).1 (hdk.trans_lt (hn.trans_le (min_le_right _ _))))
  simpa [mul_comm] using hR


noncomputable def clampLag (A B s : ℝ) : Lag :=
  ⟨max 0 (min 1 (affineLag A B s)),⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩⟩

theorem continuous_clampLag (A B : ℝ) : Continuous (clampLag A B) := by
  unfold clampLag affineLag
  exact (continuous_const.max (continuous_const.min ((continuous_const.mul continuous_id).add continuous_const))).subtype_mk _

theorem SignLagWindow.chart_eq_clamp {W F A B dlo dhi ja jb}
    (D : SignLagWindow W F A B dlo dhi ja jb) {s : ℝ} (hs : s∈Ioo dlo dhi) :
    D.chart s hs=clampLag A B s := by
  apply Subtype.ext
  have h := D.chartUnit s hs
  change affineLag A B s=max 0 (min 1 (affineLag A B s))
  rw [min_eq_right h.2,max_eq_right h.1]

theorem SignLagWindow.sign_ball_serves_long_component {W F A B dlo dhi ja jb}
    (D : SignLagWindow W F A B dlo dhi ja jb) (hF : Continuous F) (pos : Bool)
    {ρ y z R : ℝ} (hρ : 0<ρ) (hy : z-R≤y) (hyz : y<z)
    (hBand : ∀ w : ℝ,|w-y|≤ρ → w∈Ioo dlo dhi ∧ 0<signChoice pos*F w) :
    ∃ C : HitComponents W pos (|A| * ρ) ja jb, ServesLag A B R C.1.1 z := by
  let I := Icc (y-ρ) (y+ρ)
  have hyI : y∈I := ⟨by linarith,by linarith⟩
  let v := clampLag A B y
  have hyD := hBand y (by simpa using hρ.le)
  have hv : v∈phaseSet W pos := by
    change clampLag A B y ∈ _
    rw [← D.chart_eq_clamp hyD.1]
    exact D.chart_strict_phase hF pos hyD.1 hyD.2
  let C := connectedComponentIn (phaseSet W pos) v
  have hImg : clampLag A B '' I ⊆ C := by
    apply (isPreconnected_Icc.image (clampLag A B) (continuous_clampLag A B).continuousOn).subset_connectedComponentIn
    · exact mem_image_of_mem _ hyI
    · rintro _ ⟨s,hs,rfl⟩
      have hs' : s-y∈Icc (-ρ) ρ := ⟨by linarith [hs.1],
        by linarith [hs.2]⟩
      have hb := hBand s (abs_le.2 hs')
      rw [← D.chart_eq_clamp hb.1]
      exact D.chart_strict_phase hF pos hb.1 hb.2
  have hl I₀ (hi : I₀∈I) : (clampLag A B I₀:ℝ)=affineLag A B I₀ := by
    have hAbs : |I₀-y|≤ρ := abs_le.2 ⟨by linarith [hi.1],
      by linarith [hi.2]⟩
    rw [← D.chart_eq_clamp (hBand _ hAbs).1]
    rfl
  have hlo : y-ρ∈I := ⟨le_rfl,by linarith⟩
  have hhi : y+ρ∈I := ⟨by linarith,le_rfl⟩
  have hClo := hImg (mem_image_of_mem _ hlo)
  have hChi := hImg (mem_image_of_mem _ hhi)
  have hwidth : |A| * ρ<componentWidth C := by
    have hk : 0 < |A| * ρ := mul_pos (abs_pos.2 D.slope) hρ
    have h1 := component_min_le hClo
    have h2 := component_le_max hChi
    have h3 := component_min_le hChi
    have h4 := component_le_max hClo
    rw [hl _ hlo] at h1 h4
    rw [hl _ hhi] at h2 h3
    unfold affineLag at h1 h2 h3 h4
    unfold componentWidth
    by_cases hA : 0≤A
    · rw [abs_of_nonneg hA] at hk ⊢
      nlinarith only [h1,h2,hk]
    · rw [abs_of_neg (lt_of_not_ge hA)] at hk ⊢
      nlinarith only [h3,h4,hk]
  let CL : LongComponents W pos (|A| * ρ) := ⟨C,⟨⟨v,hv,rfl⟩,hwidth⟩⟩
  have hvC : v∈C := mem_connectedComponentIn hv
  have hpv : (v:ℝ)∈Ioo ja jb := by rw [hl _ hyI]; exact D.chartInside _ hyD.1
  exact ⟨⟨CL,v,hvC,hpv⟩,y,hy,hyz,v,hvC,hl _ hyI⟩

end BrownianSpan
