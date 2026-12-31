import SemidiskSmoothSlabBound
import SemidiskMollSupport
noncomputable section
open Set Filter MeasureTheory Metric EndoJordan EndoConnected
open scoped Topology InnerProductSpace ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 200000

theorem affineCoord_bound (L:Point→L[ℝ]ℝ) (hL:‖L‖=1) (p z:Point) :
    |affineCoord L p z|≤dist z p := by
  have H:=L.le_opNorm (z-p)
  rw [hL,one_mul,←dist_eq_norm,Real.norm_eq_abs] at H
  exact H

theorem interiorRep_slab {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (u:H10 Ω) (hu:WeakGround u) (L:Point→L[ℝ]ℝ) (hL:‖L‖=1) (p:Point) {D:ℝ}
    (hD:0<D) (hs:∀ y∈Ω,0<affineCoord L p y ∧ affineCoord L p y<D) (x:Point) (hx:x∈Ω):
    interiorRep u x≤(firstLambda Ω*groundMollBound Ω+1)*affineCoord L p x*(D-affineCoord L p x) := by
  let A:=firstLambda Ω*groundMollBound Ω+1
  have hA:0<A:=by dsimp [A]; linarith [mul_nonneg (firstLambda_positive ho hb hn).le (groundMollBound_nonneg Ω)]
  let m:=mass Ω u
  have H(n:ℕ):mollify (absDelta n) (absDelta_pos n) m x≤slabBarrier L p D (absDelta n) A x := by
    let f:=mollify (absDelta n) (absDelta_pos n) m
    have hf:ContDiff ℝ ∞ f:=mollify_ground_smooth u _ _
    have hc:HasCompactSupport f:=moll_support_compact ho hb u _ _
    have hF(z:Point):0≤f z ∧ f z≤groundMollBound Ω:=ground_moll_uniform ho hb hn u hu _ _ z
    exact smooth_slab_bound hf hc (firstLambda_positive ho hb hn).le (groundMollBound_nonneg Ω)
      (fun z=>(hF z).1) (fun z=>(hF z).2) (mollify_ground_subsolution u hu _ _)
      L hL p hD (absDelta_pos n) (moll_support_slab ho u _ _ L hL p D hs) x
      ⟨by linarith [(hs x hx).1,absDelta_pos n],by linarith [(hs x hx).2,absDelta_pos n]⟩
  have hL1:=interiorRep_tendsto ho hb hn u hu hx
  have hL2:Tendsto (fun n=>slabBarrier L p D (absDelta n) A x) atTop
      (𝓝 (A*affineCoord L p x*(D-affineCoord L p x))) := by
    unfold slabBarrier
    have hT:Tendsto (fun n=>affineCoord L p x+absDelta n) atTop (𝓝 (affineCoord L p x)) := by simpa using absDelta_tendsto.const_add _
    have hT2:Tendsto (fun n=>D+absDelta n-affineCoord L p x) atTop (𝓝 (D-affineCoord L p x)) := by simpa using (absDelta_tendsto.const_add D).sub_const (affineCoord L p x)
    exact (hT.const_mul A).mul hT2
  exact le_of_tendsto_of_tendsto' hL1 hL2 H

theorem interiorRep_distance_bound {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) :
    ∃ C:ℝ,0<C ∧ ∀ x p:Point,p∉Ω→interiorRep u x≤C*dist x p := by
  obtain ⟨R,hR⟩:=hb.subset_closedBall (0:Point)
  let D:=2*|R|+2
  let A:=firstLambda Ω*groundMollBound Ω+1
  let C:=A*D+groundMollBound Ω
  have hD:0<D:=by dsimp [D];positivity
  have hA:0<A:=by dsimp [A];linarith [mul_nonneg (firstLambda_positive ho hb hn).le (groundMollBound_nonneg Ω)]
  have hC:0<C:=by dsimp [C];linarith [mul_pos hA hD,groundMollBound_nonneg Ω]
  refine ⟨C,hC,fun x p hp=>?_⟩
  by_cases hx:x∈Ω
  · by_cases hxp:dist x p≤1
    · obtain ⟨L,hL,hpos⟩:=supporting_affine ho hconv hn hp
      have hs(y:Point) (hy:y∈Ω):0<affineCoord L p y ∧ affineCoord L p y<D := by
        refine ⟨hpos y hy,?_⟩
        have h1:=hR hy
        have h2:=hR hx
        rw [mem_closedBall] at h1 h2
        have hd:dist y p≤dist y 0+dist x 0+dist x p:=by
          have H1:=dist_triangle y 0 x
          rw [dist_comm 0 x] at H1
          exact (dist_triangle y x p).trans (by linarith)
        have H:affineCoord L p y≤dist y p:=(le_abs_self _).trans (affineCoord_bound L hL p y)
        dsimp [D]
        linarith [le_abs_self R]
      have H:=interiorRep_slab ho hb hn u hu L hL p hD hs x hx
      have hq:=hs x hx
      have hqB:affineCoord L p x≤dist x p:=(le_abs_self _).trans (affineCoord_bound L hL p x)
      apply H.trans
      change A*affineCoord L p x*(D-affineCoord L p x)≤C*dist x p
      calc A*affineCoord L p x*(D-affineCoord L p x)≤A*affineCoord L p x*D :=
        mul_le_mul_of_nonneg_left (by linarith [hq.1]) (mul_nonneg hA.le hq.1.le)
        _=A*D*affineCoord L p x:=by ring
        _≤A*D*dist x p:=mul_le_mul_of_nonneg_left hqB (mul_nonneg hA.le hD.le)
        _≤C*dist x p:=mul_le_mul_of_nonneg_right (by dsimp [C];linarith [groundMollBound_nonneg Ω]) dist_nonneg
    · have H:1≤dist x p:=(lt_of_not_ge hxp).le
      calc interiorRep u x≤groundMollBound Ω:=(interiorRep_uniform ho hb hn u hu x).2
        _≤C:=by dsimp [C];linarith [mul_nonneg hA.le hD.le]
        _≤C*dist x p:=by simpa using mul_le_mul_of_nonneg_left H hC.le
  · rw [interiorRep_zero u x hx];positivity

theorem interiorRep_continuous {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u):Continuous (interiorRep u) := by
  obtain ⟨C,hC,hB⟩:=interiorRep_distance_bound ho hb hn hconv u hu
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx:x∈Ω
  · exact ((interiorRep_smooth ho hb hn u hu).continuousOn x hx).continuousAt (ho.mem_nhds hx)
  · rw [ContinuousAt,interiorRep_zero u x hx]
    have hc:Continuous (fun z:Point=>C*dist z x):=continuous_const.mul (continuous_id.dist continuous_const)
    have H:Tendsto (fun z:Point=>C*dist z x) (𝓝 x) (𝓝 0) := by simpa using (hc.continuousAt : ContinuousAt (fun z:Point=>C*dist z x) x).tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
      (fun z=>(interiorRep_uniform ho hb hn u hu z).1) (fun z=>hB z x hx)

#print axioms interiorRep_slab
#print axioms interiorRep_distance_bound
#print axioms interiorRep_continuous
end SemidiskPhysical
