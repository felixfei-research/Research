import RobinLimitStripGeometry
import RobinLpJointAELimit
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1700000
theorem ae_exists_open_interval {p:ℝ→Prop} (h:∀ᵐ y ∂(volume:Measure ℝ),p y) {a b:ℝ} (hab:a<b) :
    ∃ y∈Ioo a b,p y := by
  by_contra H
  have h0:∀ᵐ y ∂(volume:Measure ℝ),y∉Ioo a b:=h.mono fun y hy hY=>H ⟨y,hY,hy⟩
  have hZ:=measure_eq_zero_iff_ae_notMem.mpr h0
  rw [Real.volume_Ioo] at hZ
  exact (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)) hZ
theorem ae_fiber_rank_one_limit (J:Set ℝ) (a b k:ℝ) (hk:0≤k) (hk':k≤Real.pi)
    (C:ℕ→ℝ→ℝ) (U R:ℕ→Point 2→ℝ) (M:ℕ→Point 2→ℝ) (V:Point 2→ℝ)
    (hU:∀ᵐ z ∂(volume:Measure (Point 2)),Tendsto (fun n=>U n z) atTop (𝓝 (V z)))
    (hRem:∀ᵐ z ∂(volume:Measure (Point 2)),Tendsto (fun n=>R n z) atTop (𝓝 0))
    (hE:∀ᵐ z ∂(volume:Measure (Point 2)),z∈limitStrip J a b→∀ᶠ n in atTop,R n z=U n z-C n (euclideanX z)*M n z)
    (hM:∀ z∈limitStrip J a b,Tendsto (fun n=>M n z) atTop (𝓝 (stripMode a b k z))) :
    ∃ A:ℝ→ℝ,∀ᵐ x ∂(volume:Measure ℝ),x∈J→
      Tendsto (fun n=>C n x) atTop (𝓝 (A x)) ∧
      ∀ᵐ y ∂(volume:Measure ℝ),y∈Ioo (a*x+b) (a*x+b+1)→V (planeCart x y)=A x*stripMode a b k (planeCart x y) := by
  have hP:∀ᵐ z ∂(volume:Measure (Point 2)),z∈limitStrip J a b→
      Tendsto (fun n=>C n (euclideanX z)) atTop (𝓝 (V z/stripMode a b k z)) := by
    filter_upwards [hU,hRem,hE] with z hU hR hE hz
    have hPos:0<stripMode a b k z:=strip_mode_positive hk hk' hz.2.1 hz.2.2
    have h:=((hU.sub hR).div (hM z hz) hPos.ne')
    have hN:∀ᶠ n in atTop,0<M n z:=(hM z hz).eventually_const_lt hPos
    apply (show Tendsto (fun n=>(U n z-R n z)/M n z) atTop (𝓝 (V z/stripMode a b k z)) by simpa only [sub_zero] using h).congr'
    filter_upwards [hE hz,hN] with n hn hn'
    rw [hn,show U n z-(U n z-C n (euclideanX z)*M n z)=C n (euclideanX z)*M n z by ring,mul_div_cancel_right₀ _ hn'.ne']
  have hProduct:= (euclideanCoordinates_volumePreserving.symm euclideanCoordinates).quasiMeasurePreserving.ae hP
  have hFiber:=Measure.ae_ae_of_ae_prod (show ∀ᵐ p:ℝ×ℝ ∂(volume:Measure ℝ).prod volume,
    planeCart p.1 p.2∈limitStrip J a b→Tendsto (fun n=>C n (euclideanX (planeCart p.1 p.2))) atTop
      (𝓝 (V (planeCart p.1 p.2)/stripMode a b k (planeCart p.1 p.2))) from by
    exact hProduct)
  have hAll:∀ᵐ x ∂(volume:Measure ℝ),x∈J→∃ A:ℝ,Tendsto (fun n=>C n x) atTop (𝓝 A) ∧
      ∀ᵐ y ∂(volume:Measure ℝ),y∈Ioo (a*x+b) (a*x+b+1)→V (planeCart x y)=A*stripMode a b k (planeCart x y) := by
    filter_upwards [hFiber] with x hx hX
    have hY:∀ᵐ y ∂(volume:Measure ℝ),y∈Ioo (a*x+b) (a*x+b+1)→
      Tendsto (fun n=>C n x) atTop (𝓝 (V (planeCart x y)/stripMode a b k (planeCart x y))) := by
      filter_upwards [hx] with y hy hY
      exact (by simpa only [planeCart_x] using hy (by simpa [limitStrip,planeCart_x,planeCart_y] using And.intro hX hY))
    obtain ⟨y,hy,hT⟩:=ae_exists_open_interval hY (show a*x+b<a*x+b+1 by linarith)
    let A:=V (planeCart x y)/stripMode a b k (planeCart x y)
    have hA:=hT hy
    refine ⟨A,hA,?_⟩
    filter_upwards [hY] with t ht ht'
    have hEq:=tendsto_nhds_unique (ht ht') hA
    have hPos:0<stripMode a b k (planeCart x t):=by
      unfold stripMode;rw [planeCart_x,planeCart_y]
      exact strip_mode_positive hk hk' ht'.1 ht'.2
    exact (div_eq_iff hPos.ne').mp hEq
  classical
  let A (x:ℝ):ℝ:=if h:∃ A:ℝ,Tendsto (fun n=>C n x) atTop (𝓝 A) ∧
      ∀ᵐ y ∂(volume:Measure ℝ),y∈Ioo (a*x+b) (a*x+b+1)→V (planeCart x y)=A*stripMode a b k (planeCart x y)
    then h.choose else 0
  refine ⟨A,?_⟩
  filter_upwards [hAll] with x hx hX
  have H:=hx hX
  simpa only [A,dif_pos H] using H.choose_spec
#print axioms ae_exists_open_interval
#print axioms ae_fiber_rank_one_limit
end RobinFull
