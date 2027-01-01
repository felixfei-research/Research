import RobinLocalTrialSequence
import RobinLocalizedPotentialContinuous
import RobinStripMassEndpointReadout
import RobinStripWronskian
import RobinStripODEContradiction
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
open SharpSteklov RobinInterval
set_option maxHeartbeats 1700000
structure StripLimitData where
  K:ℕ→DiameterAlignedBody
  β:ℕ→ℝ
  hβ:∀ n,0<β n
  E:ℕ→Fin 2→ℝ
  u:∀ n,Fin 2→H1 (alignedRobinRegion (K n))
  V:Fin 2→Lp ℝ 2 (volume:Measure (Point 2))
  P:Fin 2→Fin 2→Lp ℝ 2 (volume:Measure (Point 2))
  J:Set ℝ
  Jopen:IsOpen J
  Jconv:Convex ℝ J
  Jcore:Ioo (-1/4:ℝ) (1/4)⊆J
  a:ℝ
  b:ℝ
  p:ℝ
  k:ℝ
  e₀:ℝ
  q:ℝ→ℝ
  C:ℝ
  Cnonneg:0≤C
  pnonneg:0≤p
  pLimit:(Tendsto (fun n=>β n*alignedThickness (K n)) atTop (𝓝 p) ∧ k=2*evenRoot (p/2)) ∨
    (Tendsto (fun n=>β n*alignedThickness (K n)) atTop atTop ∧ k=Real.pi)
  kBounds:0≤k ∧ k≤Real.pi
  qmeas:Measurable q
  qcont:ContinuousOn q J
  hR:∀ n,alignedThickness (K n)≤alignedLocalizationRadius (K n) (β n)
  hρ:Tendsto (fun n=>alignedThickness (K n)/alignedLocalizationRadius (K n) (β n)) atTop (𝓝 0)
  hGap:Tendsto (fun n=>E n 1-E n 0) atTop (𝓝 0)
  hE0:∀ i,Tendsto (fun n=>(alignedLocalizationRadius (K n) (β n))^2*(E n i-alignedThreshold (K n) (β n))) atTop (𝓝 e₀)
  hO:Orthonormal ℝ V
  hEigen:∀ n i,WeakRobinEigen (alignedRobinCentered (K n)) (β n) (E n i) (u n i)
  hMass:∀ n i,‖H1Mass (alignedRobinRegion (K n)) (u n i)‖=1
  hBound:∀ n i,‖localizedLift (K n) (β n) (hβ n) (u n i)‖≤C
  hTrace:∀ n i,β n*(alignedThickness (K n))^2*‖H1Trace (alignedRobinCentered (K n)) (u n i)‖^2≤C
  hV:∀ i,Tendsto (fun n=>globalH1Mass (localizedRegion (K n) (β n) (hβ n)) (localizedLift (K n) (β n) (hβ n) (u n i))) atTop (𝓝 (V i))
  hP:∀ j i (L:Lp ℝ 2 (volume:Measure (Point 2))→L[ℝ]ℝ),
    Tendsto (fun n=>L (globalPartial (localizedRegion (K n) (β n) (hβ n)) (localizedLift (K n) (β n) (hβ n) (u n i)) j)) atTop (𝓝 (L (P j i)))
  hS:∀ l r, l ∈ J → r ∈ J→∀ᶠ n in atTop,∀ x ∈ Icc l r,localizedAxial (K n) (β n) (hβ n) x∈Ioo (0:ℝ) 1
  hQ:∀ l r, l ∈ J → r ∈ J→TendstoUniformlyOn (fun n=>localizedPotential (K n) (β n) (hβ n)) q atTop (Icc l r)
  hRoof:∀ l r, l ∈ J → r ∈ J→TendstoUniformlyOn (fun n=>localizedRoof (K n) (β n) (hβ n)) (fun x=>a*x+b+1) atTop (Icc l r)
  hFloor:∀ l r, l ∈ J → r ∈ J→TendstoUniformlyOn (fun n=>localizedFloor (K n) (β n) (hβ n)) (fun x=>a*x+b) atTop (Icc l r)
  hRank:∀ i,∀ᵐ p:ℝ×ℝ ∂(volume:Measure (ℝ×ℝ)),V i (stripCoordinates a b p)=stripProfile J a b k (V i) p.1*stripCosCut k p.2
namespace StripLimitData
def A (s:StripLimitData) (i:Fin 2):ℝ→ℝ:=stripProfile s.J s.a s.b s.k (s.V i)
theorem hAmeas (s:StripLimitData) (i:Fin 2):Measurable (s.A i):=strip_profile_measurable s.Jopen.measurableSet s.a s.b s.k (Lp.stronglyMeasurable (s.V i)).measurable
theorem hALp (s:StripLimitData) (i:Fin 2):MemLp (s.A i) 2 volume:=
  (memLp_two_iff_integrable_sq (s.hAmeas i).aestronglyMeasurable).2 (strip_profile_square_integrable s.J s.Jopen.measurableSet s.a s.b s.k (s.V i) s.kBounds.1 s.kBounds.2 (s.hRank i))
theorem hRoofPoint (s:StripLimitData) (x:ℝ) (hx:x∈s.J):Tendsto (fun n=>localizedRoof (s.K n) (s.β n) (s.hβ n) x) atTop (𝓝 (s.a*x+s.b+1)):=
  (s.hRoof x x hx hx).tendsto_at (by simp)
theorem hFloorPoint (s:StripLimitData) (x:ℝ) (hx:x∈s.J):Tendsto (fun n=>localizedFloor (s.K n) (s.β n) (s.hβ n) x) atTop (𝓝 (s.a*x+s.b)):=
  (s.hFloor x x hx hx).tendsto_at (by simp)
theorem hWidthPoint (s:StripLimitData) (x:ℝ) (hx:x∈s.J):Tendsto (fun n=>localizedWidth (s.K n) (s.β n) (s.hβ n) x) atTop (𝓝 1):=by
  simp_rw [localized_width_eq_graphs]
  convert (s.hRoofPoint x hx).sub (s.hFloorPoint x hx) using 1 <;> ring
theorem hFreq (s:StripLimitData) (x:ℝ) (hx:x∈s.J):Tendsto (fun n=>localizedModeFrequency (s.K n) (s.β n) (s.hβ n) x) atTop (𝓝 s.k):=by
  rcases s.pLimit with ⟨h,hk⟩|⟨h,hk⟩
  · rw [hk];exact moving_frequency_finite_limit h (s.hWidthPoint x hx)
  · rw [hk];exact moving_frequency_infty_limit h (s.hWidthPoint x hx)
theorem hSlab (s:StripLimitData) (z:Point 2) (hz:z∈limitStrip s.J s.a s.b):|euclideanY z|≤1:=by
  have hS (x:ℝ) (hx:x∈s.J):∀ᶠ n in atTop,localizedAxial (s.K n) (s.β n) (s.hβ n) x∈Ioo (0:ℝ) 1:=(s.hS x x hx hx).mono fun n hn=>hn x (by simp)
  obtain ⟨n,hn⟩:=((localized_strip_pointwise s.K s.β s.hβ s.J s.a s.b hS s.hRoofPoint s.hFloorPoint).1 z hz).exists
  exact (localized_region_box (s.K n) (s.hβ n) hn).2
theorem hInterior (s:StripLimitData) (x:ℝ) (hx:x∈s.J):∀ᶠ n in atTop,localizedAxial (s.K n) (s.β n) (s.hβ n) x∈Ioo (0:ℝ) 1:=
 (s.hS x x hx hx).mono fun n hn=>hn x (by simp)
end StripLimitData
#print axioms StripLimitData.hALp
#print axioms StripLimitData.hFreq
#print axioms StripLimitData.hSlab
end RobinFull
