import MZFeedbackSmoothDuhamel

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MZFeedbackUnrestricted
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]

theorem causal_eq_mild {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (S : ℝ → G →L[ℂ] G) (f : ℝ → G) {t : ℝ} (ht : 0≤t) :
    causalDuhamel S f t=MZRawDyson.forcingU S f t := by
  rw [causalDuhamel,MZRawDyson.forcingU,←intervalIntegral.integral_of_le ht]
  simpa only [sub_self,sub_zero,sub_sub_cancel] using
    (intervalIntegral.integral_comp_sub_left (f:=fun s => S s (f (t-s)))
      (a:=(0:ℝ)) (b:=t) t).symm

theorem smooth_zero_initial_feedback
    (L : H →ₗ.[ℂ] H) (hL : MZYosida.Dissipative L) (hLc : L.IsClosed)
    (R : H →L[ℂ] H) (ρ : ℝ) (hρ : 0<ρ)
    (hR : ∀ k : H, (R k,(ρ:ℂ) • R k-k) ∈ L.graph)
    (F dF ddF : ℝ → H) (hFperp : ∀ t,F t∈Kᗮ)
    (hF : Continuous F) (hdF : Continuous dF) (hddF : Continuous ddF)
    (hFF : ∀ t,HasDerivAt F (dF t) t) (hdFF : ∀ t,HasDerivAt dF (ddF t) t)
    (hn : ∀ t≤0,F t=0) (hdn : ∀ t≤0,dF t=0) (hddn : ∀ t≤0,ddF t=0) :
    ∃ (q : ℝ → K) (r : ℝ → H), Continuous q ∧ Continuous r ∧ q 0=0 ∧
      (∀ t≥0,r t∈Kᗮ) ∧
      ∀ t≥0, (MZRaw.prim (fun s => (q s:H)+r s) t,
        (q t:H)+(ρ:ℂ) • MZRaw.prim r t-MZRaw.prim F t) ∈ L.graph := by
  let d := fun t => R (F t)
  let d' := fun t => R (dF t)
  let f : ℝ → K := fun t => Q K ((ρ:ℂ) • d t-F t-d' t)
  let df : ℝ → K := fun t => Q K ((ρ:ℂ) • d' t-dF t-R (ddF t))
  have hdcont : Continuous d := R.continuous.comp hF
  have hdcont' : Continuous d' := R.continuous.comp hdF
  have hf : Continuous f := (Q K).continuous.comp
    (((continuous_const.smul hdcont).sub hF).sub hdcont')
  have hdf : Continuous df := (Q K).continuous.comp
    (((continuous_const.smul hdcont').sub hdF).sub (R.continuous.comp hddF))
  have hd (t : ℝ) : HasDerivAt d (d' t) t :=
    ((R.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hFF t))
  have hd' (t : ℝ) : HasDerivAt d' (R (ddF t)) t :=
    ((R.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hdFF t))
  have hfd (t : ℝ) : HasDerivAt f (df t) t := by
    have hh := ((((hd t).const_smul (ρ:ℂ)).sub (hFF t)).sub (hd' t))
    exact ((Q K).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hh
  have hfn (t : ℝ) (ht : t≤0) : f t=0 := by simp [f,d,d',hn t ht,hdn t ht]
  have hdfn (t : ℝ) (ht : t≤0) : df t=0 := by simp [df,d',hdn t ht,hddn t ht]
  obtain ⟨S,hS,hSgen,hSc,hSgraph⟩ := actual_hidden_feedback_semigroup K L hL R ρ hρ hR
  let A := compressed K R ρ
  have hAg : A.graph=graph K R ρ := compressed_graph K L hL R ρ hρ hR
  have hAc : A.IsClosed := by
    have hfact (x : A.domain) : (inner ℂ (x:K) (A x)).re ≤ 0 := by
      have hx := A.mem_graph x
      rw [hAg] at hx
      obtain ⟨v,_,_,he⟩ := graph_energy K L hL R ρ hR hx
      exact le_trans (le_add_of_nonneg_right (mul_nonneg hρ.le (sq_nonneg _))) he
    apply MZYosida.graph_closed_of_range A hfact hρ
    intro k
    let x := transition K R k
    have hg : (x,(ρ:ℂ) • x-k) ∈ A.graph := by rw [hAg,graph_mem]; exact ⟨k,rfl,rfl⟩
    obtain ⟨u,hu,hAu⟩ := A.mem_graph_iff.mp hg
    refine ⟨u,?_⟩
    rw [MZYosida.shift_apply,hAu,hu]
    change (ρ:ℂ) • x - ((ρ:ℂ) • x - k)=k
    exact sub_sub_cancel _ _
  let y := causalDuhamel S f
  let b := causalDuhamel S df
  let a := fun t => b t-f t
  have hy (t : ℝ) : HasDerivAt y (b t) t :=
    causalDuhamel_derivative S hS hSc f df hf hdf hfd hfn hdfn t
  have hyc : Continuous y := continuous_iff_continuousAt.mpr (fun t => (hy t).continuousAt)
  have hbc : Continuous b := causalDuhamel_continuous S hS hSc df hdf hdfn
  have hac := hbc.sub hf
  have ha (t : ℝ) (ht : 0≤t) : (y t,a t) ∈ graph K R ρ := by
    rw [←hAg]
    exact actual_forced_differentiable_graph A hAc S hS hSgen hSc 0 f y hf hyc
      (fun s hs => by simp [y,causal_eq_mild S f hs]) ht (hy t)
  have hy' (t : ℝ) (ht : 0≤t) :
      HasDerivAt y (a t+Q K ((ρ:ℂ) • d t-F t-d' t)) t := by
    change HasDerivAt y (b t - f t + f t) t
    simpa only [sub_add_cancel] using hy t
  obtain ⟨q,r,hq,hr,hperp,hh⟩ :=
    classical_feedback_lift K L R ρ hR F d d' hFperp (fun _=>rfl) hd y a ha hy'
  have hqc : Continuous q := by rw [hq]; exact hyc.add ((Q K).continuous.comp hdcont)
  have hrc : Continuous r := by
    rw [hr]; unfold hiddenLift
    exact ((R.continuous.comp ((continuous_const.smul ((continuous_subtype_val : Continuous (fun x : K => (x:H))).comp hyc)).sub
      ((continuous_subtype_val : Continuous (fun x : K => (x:H))).comp hac))).add hdcont).sub ((continuous_subtype_val : Continuous (fun x : K => (x:H))).comp hqc)
  have hq0 : q 0=0 := by rw [hq]; simp [y,causalDuhamel,d,hn 0 le_rfl]
  refine ⟨q,r,hqc,hrc,hq0,hperp,?_⟩
  intro t ht
  let z := fun s => ((deriv q s : K):H)+(ρ:ℂ) • r s-F s
  have hzd (s : ℝ) (hs : 0≤s) : deriv q s = b s+Q K (d' s) := by
    rw [hq]
    exact ((hy s).add ((Q K).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt s (hd s))).deriv
  have hz (s : ℝ) (hs : 0≤s) : ((q s:H)+r s,z s) ∈ L.graph := by
    obtain ⟨Z,hZ,he,hder⟩ := hh s hs
    change ((q s:H)+r s,((deriv q s : K):H)+(ρ:ℂ) • r s-F s) ∈ L.graph
    rw [hder.deriv,←he]
    exact hZ
  let zc := fun s => ((b s+Q K (d' s):K):H)+(ρ:ℂ) • r s-F s
  have hzc : Continuous zc :=
    (((continuous_subtype_val : Continuous (fun x : K => (x:H))).comp (hbc.add ((Q K).continuous.comp hdcont'))).add
      (continuous_const.smul hrc)).sub hF
  have hzcc (s : ℝ) (hs : 0≤s) : zc s=z s := by dsimp [zc,z]; rw [hzd s hs]; rfl
  have h_int : (∫ s in 0..t, ((b s+Q K (d' s):K):H))=(q t:H) := by
    have hqd (s : ℝ) : HasDerivAt q (b s+Q K (d' s)) s := by
      rw [hq]
      exact (hy s).add (((Q K).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hd s))
    have hi : IntervalIntegrable (fun s => b s+Q K (d' s)) volume 0 t :=
      (hbc.add ((Q K).continuous.comp hdcont')).intervalIntegrable _ _
    change (∫ s in 0..t, K.subtypeL (b s+Q K (d' s)))=K.subtypeL (q t)
    rw [K.subtypeL.intervalIntegral_comp_comm hi,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hqd s) hi,hq0,sub_zero]
  have h_out : MZRaw.prim zc t=(q t:H)+(ρ:ℂ) • MZRaw.prim r t-MZRaw.prim F t := by
    unfold MZRaw.prim zc
    rw [intervalIntegral.integral_sub _ (hF.intervalIntegrable _ _),
      intervalIntegral.integral_add _ ((continuous_const.smul hrc).intervalIntegrable _ _),
      intervalIntegral.integral_smul,h_int]
    · exact ((continuous_subtype_val : Continuous (fun x : K => (x:H))).comp (hbc.add ((Q K).continuous.comp hdcont'))).intervalIntegrable _ _
    · exact (((continuous_subtype_val : Continuous (fun x : K => (x:H))).comp (hbc.add ((Q K).continuous.comp hdcont'))).add
        (continuous_const.smul hrc)).intervalIntegrable _ _
  by_cases ht0 : t=0
  · subst t
    simp [MZRaw.prim,hq0,L.graph.zero_mem]
  rw [←h_out]
  exact MZRawDyson.graph_interval_integral L.graph hLc (lt_of_le_of_ne ht (Ne.symm ht0))
    (fun s => (q s:H)+r s) zc
    ((((continuous_subtype_val : Continuous (fun x : K => (x:H))).comp hqc).add hrc).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hzc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [hzcc s hs.1.le]
      exact hz s hs.1.le)

end MZFeedbackUnrestricted
