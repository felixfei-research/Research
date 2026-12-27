import ChasmanBallMeanVector

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 3000000

/-- The actual distributional H¹ graph on the unit ball has the compact
embedding into L² needed for the free-plate direct method. No extension
operator, compact embedding, or regularity of the input is assumed. -/
theorem plate_actual_ball_weakH1_totallyBounded {d:ℕ}(hd:2≤d)
    (F:ℕ→(Fin d→ℝ)→ℝ)(G:ℕ→Fin d→(Fin d→ℝ)→ℝ)
    (hF:∀k,MemLp (F k) 2 (volume.restrict (actualOriginBall d)))
    (hG:∀k j,MemLp (G k j) 2 (volume.restrict (actualOriginBall d)))
    (hW:∀k j,PlateWeakPartialOn (actualOriginBall d) j (F k) (G k j))
    {M:ℝ}(hM:0≤M)
    (hMass:∀k,(∫x in actualOriginBall d,(F k x)^2)≤M)
    (hGrad:∀k,(∑j,∫x in actualOriginBall d,(G k j x)^2)≤M):
    TotallyBounded (Set.range (fun k=>(hF k).toLp (F k))):=by
  let μ:=volume.restrict (actualOriginBall d)
  let u:ℕ→Lp ℝ 2 μ:=fun k=>(hF k).toLp (F k)
  change TotallyBounded (Set.range u)
  apply Metric.uniformity_basis_dist.totallyBounded_iff.mpr
  intro ε hε
  let K:ℝ:=12*(d:ℝ)^2*(2:ℝ)^d*M
  have hK:0≤K:=by unfold K;positivity
  obtain ⟨n,hn⟩:=exists_nat_gt (2*K/ε^2+1)
  have hn1:1<(n:ℝ):=by
    have h:0≤2*K/ε^2:=by positivity
    linarith
  have hn0:0<n:=by exact_mod_cast (show 0<(n:ℝ) by linarith)
  have hSmall:K/(n:ℝ)^2<ε^2/2:=by
    apply (div_lt_iff₀ (by positivity:(0:ℝ)<(n:ℝ)^2)).2
    have H:2*K<(n:ℝ)*ε^2:=by
      have hh:2*K/ε^2<(n:ℝ):=by linarith
      exact (div_lt_iff₀ (by positivity:0<ε^2)).mp hh
    have Hn:(n:ℝ)≤(n:ℝ)^2:=by
      nlinarith only [mul_nonneg (show 0≤(n:ℝ) by positivity) (show 0≤(n:ℝ)-1 by linarith)]
    have HH:=mul_le_mul_of_nonneg_right Hn (sq_nonneg ε)
    nlinarith only [H,HH]
  let V:=volume.real (actualOriginBall d)
  have hV:0≤V:=measureReal_nonneg
  let η:=min 1 (ε^2/(12*(V+1)))
  have hη:0<η:=lt_min zero_lt_one (by positivity)
  have hη1:η≤1:=min_le_left _ _
  have hη2:η≤ε^2/(12*(V+1)):=min_le_right _ _
  have hηsq:η^2≤η:=by nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hη1)]
  have hMean:3*V*η^2≤ε^2/4:=by
    have HH:η*(12*(V+1))≤ε^2:=(le_div_iff₀ (by positivity)).mp hη2
    have HC:=mul_le_mul_of_nonneg_left hηsq (show 0≤3*V by positivity)
    nlinarith only [HH,HC,hη.le]
  obtain ⟨t,ht⟩:=plate_grid_mean_vector_finite_cover (n:=n) F hF hM hMass hη
  refine ⟨u '' (↑t:Set ℕ),t.finite_toSet.image u,?_⟩
  rintro _ ⟨k,rfl⟩
  obtain ⟨l,hl,hClose⟩:=ht k
  have HD:=plate_grid_pair_bound (n:=n) hd hn0 (F k) (F l) (G k) (G l) (hF k) (hF l)
    (hG k) (hG l) (hW k) (hW l) hη.le hClose
  have Hgrad:((∑j,∫x in actualOriginBall d,(G k j x)^2)+(∑j,∫x in actualOriginBall d,(G l j x)^2))≤2*M:=by
    linarith only [hGrad k,hGrad l]
  have HH:=mul_le_mul_of_nonneg_left Hgrad (show 0≤6*((d:ℝ)/(n:ℝ))^2*(2:ℝ)^d by positivity)
  have HD':(∫x in actualOriginBall d,(F k x-F l x)^2)<ε^2:=by
    have Heq:6*((d:ℝ)/(n:ℝ))^2*(2:ℝ)^d*(2*M)=K/(n:ℝ)^2:=by unfold K;ring
    rw [Heq] at HH
    linarith only [HD,HH,hSmall,hMean,show 0<ε^2 by positivity]
  have hD:dist (u k) (u l)<ε:=by
    have H:=plate_memLp_dist_sq (hF k) (hF l)
    change dist (u k) (u l)^2=_ at H
    rw [←H] at HD'
    exact lt_of_not_ge (fun h=>not_lt_of_ge (pow_le_pow_left₀ hε.le h 2) HD')
  exact mem_iUnion.mpr ⟨u l,mem_iUnion.mpr ⟨mem_image_of_mem u hl,hD⟩⟩

theorem plate_actual_ball_weakH1_subsequence {d:ℕ}(hd:2≤d)
    (F:ℕ→(Fin d→ℝ)→ℝ)(G:ℕ→Fin d→(Fin d→ℝ)→ℝ)
    (hF:∀k,MemLp (F k) 2 (volume.restrict (actualOriginBall d)))
    (hG:∀k j,MemLp (G k j) 2 (volume.restrict (actualOriginBall d)))
    (hW:∀k j,PlateWeakPartialOn (actualOriginBall d) j (F k) (G k j))
    {M:ℝ}(hM:0≤M)
    (hMass:∀k,(∫x in actualOriginBall d,(F k x)^2)≤M)
    (hGrad:∀k,(∑j,∫x in actualOriginBall d,(G k j x)^2)≤M):
    ∃ (u:Lp ℝ 2 (volume.restrict (actualOriginBall d))) (φ:ℕ→ℕ),
      StrictMono φ ∧ Tendsto (fun k=>(hF (φ k)).toLp (F (φ k))) atTop (𝓝 u):=by
  have hT:=plate_actual_ball_weakH1_totallyBounded hd F G hF hG hW hM hMass hGrad
  have hC:IsCompact (closure (Set.range (fun k=>(hF k).toLp (F k)))):=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨hT.closure,isClosed_closure.isComplete⟩
  obtain ⟨u,hu,φ,hφ,hlim⟩:=hC.tendsto_subseq (fun k=>subset_closure (mem_range_self k))
  exact ⟨u,φ,hφ,hlim⟩

#print axioms plate_actual_ball_weakH1_totallyBounded
#print axioms plate_actual_ball_weakH1_subsequence
end
end ChasmanFreePlate
