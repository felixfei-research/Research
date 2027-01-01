import RobinLocalizedLocalCompact
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
theorem localized_roof_floor_limit (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (J:Set ℝ) (hConv:Convex ℝ J)
    (hS:∀ a b,a∈J→b∈J→∃ A:ℝ,4≤A ∧ ∀ᶠ n in atTop,Icc a b⊆localizedSublevel (K n) (β n) (hβ n) A)
    (R F:ℝ→ℝ) (hR:∀ x∈J,Tendsto (fun n=>localizedRoof (K n) (β n) (hβ n) x) atTop (𝓝 (R x)))
    (hF:∀ x∈J,Tendsto (fun n=>localizedFloor (K n) (β n) (hβ n) x) atTop (𝓝 (F x)))
    (hν:Tendsto (fun n=>(alignedLocalizationRadius (K n) (β n))^2*alignedThreshold (K n) (β n)) atTop atTop) :
    ConcaveOn ℝ J R ∧ ConvexOn ℝ J F ∧ (∀ x∈J,R x-F x=1) ∧
    (∀ x∈J,0≤R x ∧ R x≤1 ∧ -1≤F x ∧ F x≤0) := by
  have hE (x y:ℝ) (hx:x∈J) (hy:y∈J):∀ᶠ n in atTop,
      ∀ t∈Icc (min x y) (max x y),localizedAxial (K n) (β n) (hβ n) t∈Ioo (0:ℝ) 1 := by
    have hmin:min x y∈J:=min_choice x y |>.elim (fun h=>h.symm ▸ hx) (fun h=>h.symm ▸ hy)
    have hmax:max x y∈J:=max_choice x y |>.elim (fun h=>h.symm ▸ hx) (fun h=>h.symm ▸ hy)
    obtain ⟨A,hA,h⟩:=hS _ _ hmin hmax
    exact h.mono fun n hn t ht=>(hn ht).1
  have hL (x y a b:ℝ) (ha:0≤a) (hb:0≤b) (hab:a+b=1):a*x+b*y∈Icc (min x y) (max x y):=
    convex_Icc _ _ ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩ ha hb hab
  have hC:ConcaveOn ℝ J R := by
    refine ⟨hConv,?_⟩
    intro x hx y hy a b ha hb hab
    have hxy:=hConv hx hy ha hb hab
    apply le_of_tendsto_of_tendsto ((hR x hx).const_mul a |>.add ((hR y hy).const_mul b)) (hR _ hxy)
    exact (hE x y hx hy).mono fun n hn=>
      (localized_graphs_on_interval (K n) (hβ n) hn).1.2
        ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩ ha hb hab
  have hD:ConvexOn ℝ J F := by
    refine ⟨hConv,?_⟩
    intro x hx y hy a b ha hb hab
    have hxy:=hConv hx hy ha hb hab
    apply le_of_tendsto_of_tendsto (hF _ hxy) ((hF x hx).const_mul a |>.add ((hF y hy).const_mul b))
    exact (hE x y hx hy).mono fun n hn=>
      (localized_graphs_on_interval (K n) (hβ n) hn).2.1.2
        ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩ ha hb hab
  refine ⟨hC,hD,?_,?_⟩
  · intro x hx
    obtain ⟨A,hA,hEv⟩:=hS x x hx hx
    have hh:x∈Icc x x:=by simp
    have hW:Tendsto (fun n=>1-localizedWidth (K n) (β n) (hβ n) x) atTop (𝓝 (1-(R x-F x))) := by
      simp_rw [localized_width_eq_graphs]
      exact tendsto_const_nhds.sub ((hR x hx).sub (hF x hx))
    have h0:0≤1-(R x-F x):=ge_of_tendsto hW (hEv.mono fun n hn=>(localized_width_deficit (K n) (hβ n) (hn hh).1).1)
    by_contra H
    have hPos:0<1-(R x-F x):=lt_of_le_of_ne h0 (by intro he;apply H;linarith)
    let δ:ℝ:=(1-(R x-F x))/2
    have hδ:0<δ:=by dsimp [δ];linarith
    have hB:=hW.eventually_const_lt (show δ<1-(R x-F x) by dsimp [δ];linarith)
    have hV:=hν.eventually_ge_atTop ((A+1)/δ)
    obtain ⟨n,hn,hN,hT⟩:=(hEv.and (hB.and hV)).exists
    have hU:=(localized_width_deficit (K n) (hβ n) (hn hh).1).2.trans (hn hh).2
    have hK:0≤(alignedLocalizationRadius (K n) (β n))^2*alignedThreshold (K n) (β n):=mul_nonneg (sq_nonneg _) (aligned_threshold_pos (K n) (hβ n)).le
    have hP:=mul_le_mul_of_nonneg_right hT hδ.le
    have hP':=mul_le_mul_of_nonneg_left hN.le hK
    have hEq:(A+1)/δ*δ=A+1:=div_mul_cancel₀ _ hδ.ne'
    rw [hEq] at hP
    linarith
  · intro x hx
    have h:∀ᶠ n in atTop,0≤localizedRoof (K n) (β n) (hβ n) x ∧ localizedRoof (K n) (β n) (hβ n) x≤1 ∧
      -1≤localizedFloor (K n) (β n) (hβ n) x ∧ localizedFloor (K n) (β n) (hβ n) x≤0 :=
      (hE x x hx hx).mono fun n hn=>(localized_graphs_on_interval (K n) (hβ n) hn).2.2 x
        ⟨min_le_left _ _,le_max_left _ _⟩
    exact ⟨ge_of_tendsto (hR x hx) (h.mono fun n hn=>hn.1),
      le_of_tendsto (hR x hx) (h.mono fun n hn=>hn.2.1),
      ge_of_tendsto (hF x hx) (h.mono fun n hn=>hn.2.2.1),
      le_of_tendsto (hF x hx) (h.mono fun n hn=>hn.2.2.2)⟩
#print axioms localized_roof_floor_limit
end RobinFull
