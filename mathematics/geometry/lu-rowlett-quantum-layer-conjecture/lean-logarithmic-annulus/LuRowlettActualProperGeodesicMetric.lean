import LuRowlettActualFarOutSurfaceGeometry
open Set Filter Metric Real
open scoped Topology
namespace LuRowlettLogPotential
noncomputable section

/-- The distance-parametrized splitting property of actual minimizing geodesics. -/
def GeodesicDistanceSplit (P:Type*) [MetricSpace P]:Prop:=
  ∀ (b x : P) (r : ℝ), 0 ≤ r → r ≤ dist x b → ∃ y : P, dist y b = r ∧ dist x y ≤ dist x b - r

theorem localCompactClosedBall {P:Type*} [MetricSpace P] [LocallyCompactSpace P] (x:P):
    ∃ r:ℝ,0<r ∧ IsCompact (closedBall x r):=by
  obtain ⟨K,hK,hKI,_⟩:=exists_compact_subset (U:=Set.univ) isOpen_univ (mem_univ x)
  obtain ⟨e,he,heK⟩:=Metric.isOpen_iff.mp isOpen_interior x hKI
  exact ⟨e/2,by linarith,hK.of_isClosed_subset isClosed_closedBall
    ((closedBall_subset_ball (by linarith)).trans (heK.trans interior_subset))⟩

theorem compactGeodesicBallExtends {P:Type*} [MetricSpace P] [LocallyCompactSpace P]
    (hsplit:GeodesicDistanceSplit P) (b:P) (R:ℝ) (hR:0≤R) (hK:IsCompact (closedBall b R)):
    ∃ ε:ℝ,0<ε ∧ IsCompact (closedBall b (R+ε)):=by
  classical
  let rad:=fun y:P=>Classical.choose (localCompactClosedBall y)
  have hrad:∀ y,0<rad y:=fun y=>(Classical.choose_spec (localCompactClosedBall y)).1
  have hC:∀ y,IsCompact (closedBall y (rad y)):=fun y=>(Classical.choose_spec (localCompactClosedBall y)).2
  have hcov:closedBall b R⊆⋃ y:P,ball y (rad y/2):=by
    intro y hy
    exact mem_iUnion.mpr ⟨y,mem_ball_self (by linarith [hrad y])⟩
  obtain ⟨T,hT⟩:=hK.elim_finite_subcover (fun y:P=>ball y (rad y/2)) (fun _=>isOpen_ball) hcov
  have hne:T.Nonempty:=by
    obtain ⟨y,hy,_⟩:=mem_iUnion₂.mp (hT (mem_closedBall_self hR))
    exact ⟨y,hy⟩
  let U:=T.image (fun y=>rad y/2)
  have hUne:U.Nonempty:=hne.image _
  let ε:=U.min' hUne
  have hε:0<ε:=by
    obtain ⟨y,hy,he⟩:=Finset.mem_image.mp (U.min'_mem hUne)
    change 0<U.min' hUne
    rw [←he];linarith [hrad y]
  have hεle:∀ y∈T,ε≤rad y/2:=fun y hy=>U.min'_le _ (Finset.mem_image.mpr ⟨y,hy,rfl⟩)
  have hbig:closedBall b (R+ε)⊆⋃ y∈T,closedBall y (rad y):=by
    intro x hx
    obtain ⟨p,hp,hpx⟩:∃ p∈closedBall b R,dist x p≤ε:=by
      by_cases hxR:x∈closedBall b R
      · exact ⟨x,hxR,by rw [dist_self];exact hε.le⟩
      · have hxR':R<dist x b:=lt_of_not_ge hxR
        obtain ⟨p,hp,hxp⟩:=hsplit b x R hR hxR'.le
        exact ⟨p,hp.le,hxp.trans (by have hh:dist x b≤R+ε:=hx;linarith)⟩
    obtain ⟨y,hy,hpy⟩:=mem_iUnion₂.mp (hT hp)
    apply mem_iUnion₂.mpr
    refine ⟨y,hy,?_⟩
    have hpy':dist p y<rad y/2:=hpy
    change dist x y≤rad y
    linarith [dist_triangle x p y,hεle y hy]
  exact ⟨ε,hε,(T.isCompact_biUnion (fun y _=>hC y)).of_isClosed_subset isClosed_closedBall hbig⟩

/-- Properness follows from completeness, local compactness and the actual
geodesic distance-splitting property. Compactness of finite intrinsic balls
is not an extra input. -/
theorem properFromCompleteLocalCompactGeodesic {P:Type*} [MetricSpace P]
    [CompleteSpace P] [LocallyCompactSpace P] (hsplit:GeodesicDistanceSplit P):ProperSpace P:=by
  refine ⟨?_⟩
  intro b R
  let S:={r:ℝ|IsCompact (closedBall b r)}
  have h0:(0:ℝ)∈S:=by change IsCompact (closedBall b 0);rw [closedBall_zero];exact isCompact_singleton
  have hne:S.Nonempty:=⟨0,h0⟩
  have hUnbounded:¬BddAbove S:=by
    intro hBound
    let T:=sSup S
    have hT:0≤T:=le_csSup hBound h0
    have hCompact:IsCompact (closedBall b T):=by
      apply isCompact_iff_totallyBounded_isComplete.2
      refine ⟨Metric.totallyBounded_iff.mpr ?_,isClosed_closedBall.isComplete⟩
      intro ε hε
      obtain ⟨r,hr,hTr⟩:=exists_lt_of_lt_csSup hne (show T-ε/2<T by linarith)
      have hrT:r≤T:=le_csSup hBound hr
      let s:=max 0 r
      have hsT:s≤T:=max_le hT hrT
      have hspos:0≤s:=le_max_left _ _
      have hscompact:IsCompact (closedBall b s):=by
        by_cases h:0≤r
        · rw [show s=r from max_eq_right h];exact hr
        · rw [show s=0 from max_eq_left (le_of_not_ge h),closedBall_zero];exact isCompact_singleton
      obtain ⟨U,hU,hcover⟩:=Metric.totallyBounded_iff.mp hscompact.totallyBounded (ε/2) (by linarith)
      refine ⟨U,hU,?_⟩
      intro x hx
      obtain ⟨y,hy,hxy⟩:∃ y∈closedBall b s,dist x y<ε/2:=by
        by_cases hx':x∈closedBall b s
        · exact ⟨x,hx',by rw [dist_self];linarith⟩
        · have hx'':s<dist x b:=lt_of_not_ge hx'
          obtain ⟨y,hy,hxy⟩:=hsplit b x s hspos hx''.le
          have hxb:dist x b≤T:=hx
          exact ⟨y,hy.le,hxy.trans_lt (by linarith [le_max_right (0:ℝ) r])⟩
      obtain ⟨z,hz,hyz⟩:=mem_iUnion₂.mp (hcover hy)
      exact mem_iUnion₂.mpr ⟨z,hz,by change dist x z<ε;have hh:dist y z<ε/2:=hyz;linarith [dist_triangle x y z]⟩
    obtain ⟨ε,hε,hC⟩:=compactGeodesicBallExtends hsplit b T hT hCompact
    have hmem:T+ε∈S:=hC
    have hle:=le_csSup hBound hmem
    change T+ε≤T at hle
    linarith
  obtain ⟨r,hr,hRr⟩:=not_bddAbove_iff.mp hUnbounded R
  exact (show IsCompact (closedBall b r) from hr).of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hRr.le)

#print axioms compactGeodesicBallExtends
#print axioms properFromCompleteLocalCompactGeodesic
end
end LuRowlettLogPotential
