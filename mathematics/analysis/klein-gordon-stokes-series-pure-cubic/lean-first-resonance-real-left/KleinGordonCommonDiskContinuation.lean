import KleinGordonDiskCanonicalLocalExtension

open scoped ENNReal NNReal
open Set Filter
open Classical
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

theorem dense_nonreal_directions : Dense {z : ℂ | z.im≠0} := by
  intro z
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hz : z.im≠0
  · exact ⟨z,hz,by simpa using hε⟩
  · have hzero := not_ne_iff.mp hz
    let w := z+((ε/2:ℝ):ℂ)*Complex.I
    refine ⟨w,?_,?_⟩
    · change w.im≠0
      dsimp [w]
      rw [hzero]
      linarith
    · rw [dist_eq_norm,show z-w= -(((ε/2:ℝ):ℂ)*Complex.I) by dsimp [w];ring,norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<ε/2)]
      linarith

theorem nonreal_local_extension_unique (V W : ℂ→Wiener) (p : ℂ)
    (hV : ContinuousAt V p) (hW : ContinuousAt W p)
    (he : ∀ᶠ z in nhds p,z.im≠0→V z=W z) : V p=W p := by
  let s : Set ℂ := {z | z.im≠0}
  letI : (nhdsWithin p s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense_nonreal_directions p)
  have h : V =ᶠ[nhdsWithin p s] W := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (a:=p) (s:=s)] with z hz hzs
    exact hz hzs
  exact tendsto_nhds_unique (hV.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.Tendsto.congr' h.symm (hW.tendsto.mono_left nhdsWithin_le_nhds))

noncomputable def diskExtendedBorel (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p : ℂ) : Wiener :=
  if p.im≠0 then complexBorelContinuation c C q hc3 hC hq hc p
  else if hp : diskRayGood 1 p then
    Classical.choose (actual_complexBorel_disk_local_extension c C q hc3 hC hq hc p hp) p
  else (actualWienerSeries c).sum p

theorem diskExtendedBorel_nonreal (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p : ℂ) (hp : p.im≠0) :
    diskExtendedBorel c C q hc3 hC hq hc p=complexBorelContinuation c C q hc3 hC hq hc p := by
  simp [diskExtendedBorel,hp]

/-- Analytic local fields in the pole-free disk are compatible, including
the real interior, since their restrictions on nearby nonreal points agree
with the actual canonical continuation. -/
theorem diskExtendedBorel_analyticAt_nonzero_disk (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p0 : ℂ) (hp0 : diskRayGood 1 p0) :
    AnalyticAt ℂ (diskExtendedBorel c C q hc3 hC hq hc) p0 := by
  obtain ⟨V,hV,hEq⟩ := actual_complexBorel_disk_local_extension c C q hc3 hC hq hc p0 hp0
  apply hV.congr
  filter_upwards [hV.eventually_analyticAt,hEq,hEq.eventually_nhds,diskRayGood_eventually 1 p0 hp0] with z hzV hzEq hzLocal hzgood
  by_cases hn : z.im≠0
  · rw [diskExtendedBorel_nonreal c C q hc3 hC hq hc z hn,hzEq hn]
  · simp only [diskExtendedBorel,if_neg hn,dif_pos hzgood]
    let W := Classical.choose (actual_complexBorel_disk_local_extension c C q hc3 hC hq hc z hzgood)
    have hW := Classical.choose_spec (actual_complexBorel_disk_local_extension c C q hc3 hC hq hc z hzgood)
    apply nonreal_local_extension_unique V W z hzV.continuousAt hW.1.continuousAt
    filter_upwards [hzLocal,hW.2] with w hv hw hnr
    exact (hv hnr).trans (hw hnr).symm

/-- Whole-neighborhood overlap also survives the real-axis continuation
at zero. -/
theorem diskExtendedBorel_germ_overlap (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    diskExtendedBorel c C q hc3 hC hq hc =ᶠ[nhds 0] (actualWienerSeries c).sum := by
  have he := complexBorelContinuation_germ_overlap c C q hc3 hC hq hc
  obtain ⟨_,hr,hgerm⟩ := actual_wiener_holomorphic_germ c C q hc3 hC hq hc
  have hg : AnalyticAt ℂ (actualWienerSeries c).sum 0 :=
    hgerm.analyticOnNhd 0 (by rw [EMetric.mem_ball,edist_self];exact hr)
  filter_upwards [he,he.eventuallyEq_nhds,hg.eventually_analyticAt] with z hz hzloc hzA
  by_cases hn : z.im≠0
  · rw [diskExtendedBorel_nonreal c C q hc3 hC hq hc z hn,hz]
  · by_cases hgood : diskRayGood 1 z
    · simp only [diskExtendedBorel,if_neg hn,dif_pos hgood]
      let W := Classical.choose (actual_complexBorel_disk_local_extension c C q hc3 hC hq hc z hgood)
      have hW := Classical.choose_spec (actual_complexBorel_disk_local_extension c C q hc3 hC hq hc z hgood)
      apply nonreal_local_extension_unique W (actualWienerSeries c).sum z hW.1.continuousAt hzA.continuousAt
      filter_upwards [hzloc,hW.2] with w hv hw hnr
      exact (hw hnr).trans hv
    · simp [diskExtendedBorel,hn,hgood]

/-- A single holomorphic continuation of the actual normalized Borel germ
on both half-planes and the entire open disk up to the first odd resonance
|p|=sqrt(8). No boundary value at the two real resonance points is claimed. -/
theorem actual_germ_holomorphic_first_resonance_disk (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    ∃ U : ℂ→Wiener,AnalyticOnNhd ℂ U {z : ℂ | z.im≠0 ∨ ‖z‖^2<8} ∧
      U=ᶠ[nhds 0] (actualWienerSeries c).sum ∧
      ∀ p : ℂ,p.im≠0 → U p=complexBorelContinuation c C q hc3 hC hq hc p := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  have he := diskExtendedBorel_germ_overlap c C q hc3 hC hq hc
  refine ⟨U,?_,he,fun p hp=>diskExtendedBorel_nonreal c C q hc3 hC hq hc p hp⟩
  intro p hp
  rcases hp with hn|hd
  · have h := complexBorelContinuation_analyticAt c C q hc3 hC hq hc p hn
    apply h.congr
    have ev : ∀ᶠ z in nhds p,z.im≠0 := Complex.continuous_im.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hn)
    exact ev.mono (fun z hz=>(diskExtendedBorel_nonreal c C q hc3 hC hq hc z hz).symm)
  · by_cases hp0 : p=0
    · subst p
      obtain ⟨_,hr,hgerm⟩ := actual_wiener_holomorphic_germ c C q hc3 hC hq hc
      have hg : AnalyticAt ℂ (actualWienerSeries c).sum 0 :=
        hgerm.analyticOnNhd 0 (by rw [EMetric.mem_ball,edist_self];exact hr)
      exact hg.congr he.symm
    · exact diskExtendedBorel_analyticAt_nonzero_disk c C q hc3 hC hq hc p ⟨hp0,by simpa using hd⟩

end KGActual
#print axioms KGActual.actual_germ_holomorphic_first_resonance_disk
