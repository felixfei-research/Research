import BaurGeneralDiskSortedSpectrum

/-! The ordinary joint continuity of regular radial eigenfunctions
in hole/outer-radius parameter and radial coordinate supplies the
uniform compact amplitude upper bound and strictly positive fixed
interior mass lower bound used by the general cutoff argument.
No uniform bound or positive interior constant is assumed. -/
set_option maxHeartbeats 7000000
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology BigOperators
namespace BaurAnnulus

theorem actual_radial_continuous_family_local_bounds (beta r t:ℝ)
    (hb:0<beta) (hr:0≤r) (hrt:r<t) (ht:t≤beta)
    (V:ℝ×ℝ→ℝ) (hV:ContinuousOn V (Icc (0:ℝ) 1 ×ˢ Icc 0 (beta+1)))
    (hPos:∀ x∈Icc r t,0<V (0,x)):
    ∃ c C:ℝ,0<c∧0≤C∧∀ᶠ α in 𝓝[>] (0:ℝ),
      (∀ x∈Icc r t,c≤V (α,x))∧(∀ x∈Icc 0 (beta+α),‖V (α,x)‖≤C):=by
  let R:=Icc (0:ℝ) 1 ×ˢ Icc 0 (beta+1)
  have hR:IsCompact R:=isCompact_Icc.prod isCompact_Icc
  have hSlice:ContinuousOn (fun x=>V (0,x)) (Icc r t):=by
    apply hV.comp (continuous_const.prodMk continuous_id).continuousOn
    intro x hx
    exact ⟨⟨le_rfl,zero_le_one⟩,⟨hr.trans hx.1,(hx.2.trans ht).trans (by linarith)⟩⟩
  obtain ⟨x0,hx0,hmin⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hrt.le) hSlice
  let c:=V (0,x0)/2
  have hc:0<c:=div_pos (hPos x0 hx0) (by norm_num)
  obtain ⟨K,hK⟩:BddAbove ((fun p=>‖V p‖)'' R):=hR.bddAbove_image hV.norm
  let C:=max K 0
  obtain ⟨δ,hδ,hUC⟩:∃ δ>0,∀ x∈R,∀ y∈R,dist x y<δ→dist (V x) (V y)<c:=
    (Metric.uniformContinuousOn_iff.mp (hR.uniformContinuousOn_of_continuous hV)) c hc
  have hid:Tendsto (fun α:ℝ=>α) (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
  refine ⟨c,C,hc,le_max_right _ _,?_⟩
  filter_upwards [self_mem_nhdsWithin,hid.eventually (Iio_mem_nhds hδ),hid.eventually (Iio_mem_nhds (show 0<(1:ℝ) by norm_num))]
    with α (hα:0<α) haδ ha1
  constructor
  · intro x hx
    have hxR:(α,x)∈R:=⟨⟨hα.le,ha1.le⟩,⟨hr.trans hx.1,by linarith [hx.2]⟩⟩
    have h0R:((0:ℝ),x)∈R:=⟨⟨le_rfl,zero_le_one⟩,⟨hr.trans hx.1,by linarith [hx.2]⟩⟩
    have hd:dist (α,x) ((0:ℝ),x)<δ:=by
      rw [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,abs_of_pos hα,max_eq_left hα.le]
      exact haδ
    have hh:=hUC _ hxR _ h0R hd
    rw [Real.dist_eq] at hh
    have hmin':V (0,x0)≤V (0,x):=hmin hx
    unfold c at *
    linarith [(abs_lt.mp hh).1]
  · intro x hx
    have hxR:(α,x)∈R:=⟨⟨hα.le,ha1.le⟩,⟨hx.1,by linarith [hx.2]⟩⟩
    exact (hK ⟨_,hxR,rfl⟩).trans (le_max_left _ _)

theorem actual_radial_finite_family_local_bounds (n:ℕ) (hn:0<n) (beta r t:ℝ)
    (hb:0<beta) (hr:0≤r) (hrt:r<t) (ht:t≤beta)
    (V:Fin n→ℝ×ℝ→ℝ)
    (hV:∀ i,ContinuousOn (V i) (Icc (0:ℝ) 1 ×ˢ Icc 0 (beta+1)))
    (hPos:∀ i,∀ x∈Icc r t,0<V i (0,x)):
    ∃ c C:ℝ,0<c∧0≤C∧∀ᶠ α in 𝓝[>] (0:ℝ),∀ i:Fin n,
      (∀ x∈Icc r t,c≤V i (α,x))∧(∀ x∈Icc 0 (beta+α),‖V i (α,x)‖≤C):=by
  have h(i:Fin n):∃ c C:ℝ,0<c∧0≤C∧∀ᶠ α in 𝓝[>] (0:ℝ),
      (∀ x∈Icc r t,c≤V i (α,x))∧(∀ x∈Icc 0 (beta+α),‖V i (α,x)‖≤C):=
    actual_radial_continuous_family_local_bounds beta r t hb hr hrt ht (V i) (hV i) (hPos i)
  choose c C hc hC hBounds using h
  letI:Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  let cMin:=Finset.univ.inf' Finset.univ_nonempty c
  let Csum:=∑ i,C i
  obtain ⟨i,hi,he⟩:=Finset.exists_mem_eq_inf' (s:=(Finset.univ:Finset (Fin n))) Finset.univ_nonempty c
  have hcMin:0<cMin:=by change cMin=c i at he;rw [he];exact hc i
  have hCsum:0≤Csum:=Finset.sum_nonneg (fun i _=>hC i)
  have hAll:∀ᶠ α in 𝓝[>] (0:ℝ),∀ i:Fin n,
      (∀ x∈Icc r t,c i≤V i (α,x))∧(∀ x∈Icc 0 (beta+α),‖V i (α,x)‖≤C i):=by
    simp only [eventually_all]
    exact hBounds
  refine ⟨cMin,Csum,hcMin,hCsum,?_⟩
  filter_upwards [hAll] with α hα
  intro j
  have hj:cMin≤c j:=Finset.inf'_le _ (Finset.mem_univ j)
  have hjC:C j≤Csum:=Finset.single_le_sum (fun i _=>hC i) (Finset.mem_univ j)
  exact ⟨fun x hx=>hj.trans ((hα j).1 x hx),fun x hx=>((hα j).2 x hx).trans hjC⟩

theorem actual_general_weight_lower_on_middle (m:ℕ) (r t:ℝ) (hr:1≤r) (x:ℝ) (hx:x∈Icc r t):
    Real.exp (-t)≤w m x:=by
  have hx1:1≤x:=hr.trans hx.1
  have hp:1≤x^m:=one_le_pow₀ hx1
  unfold w
  calc
    _≤Real.exp (-x):=Real.exp_le_exp.mpr (by linarith [hx.2])
    _≤x^m*Real.exp (-x):=by simpa using mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)

#print axioms BaurAnnulus.actual_radial_continuous_family_local_bounds
#print axioms BaurAnnulus.actual_radial_finite_family_local_bounds
#print axioms BaurAnnulus.actual_general_weight_lower_on_middle
end BaurAnnulus
