import OseenActualMollifierSupport
open MeasureTheory Filter Set ContinuousLinearMap Metric Function
open scoped Convolution
noncomputable section
namespace OseenStability
theorem mollify_compact_L2 (δ:ℝ) (hδ:0<δ) (f:V→ℝ) (hf:Continuous f) (hK:HasCompactSupport f):
    L2Converges (fun n=>mollify δ hδ n f) f := by
  have hfm:=mem_l2_cont_compact f hf hK
  have hmem(n:ℕ):L2mem (mollify δ hδ n f):=mollify_L2mem δ hδ n f hfm
  obtain ⟨M,hM⟩:=hK.exists_bound_of_continuous hf
  have hM0:0≤M:=(norm_nonneg _).trans (hM 0)
  have hM'(x:V):|f x|≤M:=by simpa only [Real.norm_eq_abs] using hM x
  let K:=cthickening δ (tsupport f)
  have hKc:IsCompact K := hK.isCompact.cthickening
  have hfK:tsupport f⊆K := self_subset_cthickening _
  have hmK(n:ℕ):tsupport (mollify δ hδ n f)⊆K:=
    mollify_tsupport δ hδ n f hK.isCompact subset_closure
  have hb:Integrable (K.indicator (fun _=>(2*M)^2)):=
    (integrable_indicator_iff hKc.measurableSet).2 (integrableOn_const hKc.measure_lt_top.ne)
  apply L2Converges.of_dominated _ _ _ hmem hfm hb
  · intro n;apply Eventually.of_forall;intro x
    by_cases hx:x∈K
    · rw [indicator_of_mem hx]
      have hh : |mollify δ hδ n f x-f x|≤2*M :=
        (abs_sub _ _).trans (by linarith [mollify_abs_bound δ hδ n f (l2_loc f hfm) M hM' x,hM' x])
      exact sq_le_sq.mpr (by simpa only [abs_of_nonneg (show 0≤2*M by positivity)] using hh)
    · rw [indicator_of_notMem hx]
      have h1:f x=0:=image_eq_zero_of_notMem_tsupport (fun h=>hx (hfK h))
      have h2:mollify δ hδ n f x=0:=image_eq_zero_of_notMem_tsupport (fun h=>hx (hmK n h))
      simp [h1,h2]
  · exact mollify_ae_tendsto δ hδ f (l2_loc f hfm)

theorem mollify_sub (δ:ℝ) (hδ:0<δ) (n:ℕ) (f g:V→ℝ) (hf:L2mem f) (hg:L2mem g):
    mollify δ hδ n (fun x=>f x-g x)=fun x=>mollify δ hδ n f x-mollify δ hδ n g x := by
  funext x
  simp only [mollify_as_integral,mul_sub]
  exact integral_sub (mollify_integrand δ hδ n f (l2_loc f hf) x)
    (mollify_integrand δ hδ n g (l2_loc g hg) x)

theorem mollify_L2_diff_contract (δ:ℝ) (hδ:0<δ) (n:ℕ) (f g:V→ℝ) (hf:L2mem f) (hg:L2mem g):
    ‖asL2 (mollify δ hδ n f) (mollify_L2mem δ hδ n f hf)-
      asL2 (mollify δ hδ n g) (mollify_L2mem δ hδ n g hg)‖≤‖asL2 f hf-asL2 g hg‖ := by
  have hh:=mollify_L2_contract δ hδ n (fun x=>f x-g x) (hf.sub hg)
  rw [←asL2_sub f g hf hg]
  have he:asL2 (mollify δ hδ n (fun x=>f x-g x)) (mollify_L2mem δ hδ n _ (hf.sub hg))=
    asL2 (mollify δ hδ n f) (mollify_L2mem δ hδ n f hf)-asL2 (mollify δ hδ n g) (mollify_L2mem δ hδ n g hg) := by
    rw [←asL2_sub]
    apply l2_congr_ae
    rw [mollify_sub δ hδ n f g hf hg]
  rwa [←he]

theorem mollify_L2 (δ:ℝ) (hδ:0<δ) (f:V→ℝ) (hf:L2mem f) :
    L2Converges (fun n=>mollify δ hδ n f) f := by
  refine ⟨fun n=>mollify_L2mem δ hδ n f hf,hf,?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g,hg,hgs,hgc,hfg⟩:=actual_smooth_L2_dense (asL2 f hf) (ε/4) (by positivity)
  have h:=mollify_compact_L2 δ hδ g hgs.continuous hgc
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp h.choose_spec.choose_spec (ε/4) (by positivity)
  refine ⟨N,fun n hn=>?_⟩
  have hgn:=hN n hn
  rw [dist_eq_norm] at hgn ⊢
  have hc:=mollify_L2_diff_contract δ hδ n f g hf hg
  let F:=asL2 (mollify δ hδ n f) (mollify_L2mem δ hδ n f hf)
  let G:=asL2 (mollify δ hδ n g) (mollify_L2mem δ hδ n g hg)
  let u:=asL2 f hf
  let w:=asL2 g hg
  change ‖G-w‖<ε/4 at hgn
  change ‖F-G‖≤‖u-w‖ at hc
  change ‖u-w‖<ε/4 at hfg
  change ‖F-u‖<ε
  have he:F-u=(F-G)+(G-w)+(w-u):=by abel
  rw [he]
  have hh:=norm_add_le ((F-G)+(G-w)) (w-u)
  have hh':=norm_add_le (F-G) (G-w)
  rw [norm_sub_rev w u] at hh
  linarith only [hh,hh',hc,hfg,hgn,hε]
#print axioms mollify_L2
end OseenStability
