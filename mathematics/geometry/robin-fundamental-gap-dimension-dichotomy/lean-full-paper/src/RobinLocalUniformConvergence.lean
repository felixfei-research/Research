import RobinSublevelLimitInterval
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace RobinFull
set_option maxHeartbeats 1500000
theorem local_lip_rational_cauchy {f:ℕ→ℝ→ℝ} {J:Set ℝ} (hJ:IsOpen J)
    (hLip:∀ a b,a∈J→b∈J→∃ C:NNReal,∀ᶠ n in atTop,LipschitzOnWith C (f n) (Icc a b))
    (hRat:∀ q:ℚ,(q:ℝ)∈J→CauchySeq (fun n=>f n q)) {x:ℝ} (hx:x∈J) :
    CauchySeq (fun n=>f n x) := by
  obtain ⟨r,hr,hB⟩:=Metric.mem_nhds_iff.mp (hJ.mem_nhds hx)
  let a:=x-r/2
  let b:=x+r/2
  have ha:a∈J:=hB (by rw [mem_ball,Real.dist_eq];dsimp [a];rw [show x-r/2-x= -(r/2) by ring,abs_neg,abs_of_pos (by positivity)];linarith)
  have hb:b∈J:=hB (by rw [mem_ball,Real.dist_eq];dsimp [b];rw [show x+r/2-x=r/2 by ring,abs_of_pos (by positivity)];linarith)
  have hX:x∈Icc a b:=⟨by dsimp [a];linarith,by dsimp [b];linarith⟩
  obtain ⟨C,hC⟩:=hLip a b ha hb
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let δ:=min (r/2) (ε/(4*((C:ℝ)+1)))
  have hδ:0<δ:=lt_min (by positivity) (by positivity)
  obtain ⟨q,hq⟩:=(Rat.denseRange_cast (𝕜:=ℝ)).exists_dist_lt x hδ
  have hq1:dist x (q:ℝ)<r/2:=hq.trans_le (min_le_left _ _)
  have hq2:dist x (q:ℝ)<ε/(4*((C:ℝ)+1)):=hq.trans_le (min_le_right _ _)
  have hqJ:(q:ℝ)∈J:=hB (by rw [mem_ball,dist_comm];linarith)
  have hqI:(q:ℝ)∈Icc a b:=by
    rw [Real.dist_eq,abs_lt] at hq1
    exact ⟨by dsimp [a];linarith [hq1.2],by dsimp [b];linarith [hq1.1]⟩
  have hQ:=Metric.cauchySeq_iff.mp (hRat q hqJ) (ε/2) (by positivity)
  obtain ⟨N,hN⟩:=eventually_atTop.mp hC
  obtain ⟨M,hM⟩:=hQ
  refine ⟨max N M,fun m hm n hn=>?_⟩
  have Hm:dist (f m x) (f m q)≤(C:ℝ)*dist x q:=(hN m ((le_max_left _ _).trans hm)).dist_le_mul _ hX _ hqI
  have Hn:dist (f n x) (f n q)≤(C:ℝ)*dist x q:=(hN n ((le_max_left _ _).trans hn)).dist_le_mul _ hX _ hqI
  have hSmall:(C:ℝ)*dist x q<ε/4:=by
    have H:= (lt_div_iff₀ (show 0<4*((C:ℝ)+1) by positivity)).mp hq2
    nlinarith [dist_nonneg (x:=x) (y:=(q:ℝ))]
  have hMid:=hM m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
  have H:dist (f m x) (f n x)≤dist (f m x) (f m q)+(dist (f m q) (f n q)+dist (f n q) (f n x)):=
    (dist_triangle _ _ _).trans (add_le_add_left (dist_triangle _ _ _) _)
  rw [dist_comm (f n q) (f n x)] at H
  linarith
theorem local_lip_pointwise_uniform {f:ℕ→ℝ→ℝ} {F:ℝ→ℝ} {a b:ℝ} {C:NNReal}
    (hLip:∀ᶠ n in atTop,LipschitzOnWith C (f n) (Icc a b))
    (h:∀ x∈Icc a b,Tendsto (fun n=>f n x) atTop (𝓝 (F x))) :
    TendstoUniformlyOn f F atTop (Icc a b) := by
  have hFLip:LipschitzOnWith C F (Icc a b):=by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact le_of_tendsto ((h x hx).dist (h y hy)) (hLip.mono fun n hn=>hn.dist_le_mul _ hx _ hy)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ:=ε/(4*((C:ℝ)+1))
  have hδ:0<δ:=by positivity
  obtain ⟨T,hT,hTF,hCover⟩:=isCompact_Icc.finite_cover_balls (s:=Icc a b) hδ
  have HH:∀ᶠ n in atTop,∀ x∈T,dist (F x) (f n x)<ε/2:=
    (hTF.eventually_all).mpr fun x hx=>by
      have H:=Metric.tendsto_nhds.mp (h x (hT hx)) (ε/2) (by positivity)
      exact H.mono fun n hn=>by rw [dist_comm];exact hn
  filter_upwards [hLip,HH] with n hn hN x hx
  obtain ⟨y,hyT,hy⟩:=mem_iUnion₂.mp (hCover hx)
  have hY:=hT hyT
  have h1:=hFLip.dist_le_mul x hx y hY
  have h2:=hn.dist_le_mul x hx y hY
  have hSmall:(C:ℝ)*dist x y<ε/4:=by
    have H:= (lt_div_iff₀ (show 0<4*((C:ℝ)+1) by positivity)).mp (mem_ball.mp hy)
    nlinarith [dist_nonneg (x:=x) (y:=y)]
  have H:dist (F x) (f n x)≤dist (F x) (F y)+(dist (F y) (f n y)+dist (f n y) (f n x)):=
    (dist_triangle _ _ _).trans (add_le_add_left (dist_triangle _ _ _) _)
  rw [dist_comm (f n y) (f n x)] at H
  linarith [hN y hyT]
#print axioms local_lip_rational_cauchy
#print axioms local_lip_pointwise_uniform
end RobinFull
