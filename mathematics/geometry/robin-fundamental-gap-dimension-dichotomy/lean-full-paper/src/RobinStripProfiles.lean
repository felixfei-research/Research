import RobinStripLimitData
import RobinGlobalFluxLimit
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 3000000
structure StripProfiles (s:StripLimitData) where
  B:Fin 2→ℝ→ℝ
  hBm:∀ i,Measurable (B i)
  hBL:∀ i,MemLp (B i) 2 volume
  hWeak:∀ i,IntervalWeakDerivative s.J (s.A i) (B i)
  hMom:∀ i,∀ᵐ x ∂(volume:Measure ℝ),x∈s.J→
    (∫ y in Ioo (0:ℝ) 1,stripCos s.k y*s.P 0 i (stripCoordinates s.a s.b (x,y)))=stripCosMass s.k*B i x ∧
    (∫ y in Ioo (0:ℝ) 1,deriv (stripCos s.k) y*s.P 0 i (stripCoordinates s.a s.b (x,y)))=
      -s.a*(∫ y in Ioo (0:ℝ) 1,(deriv (stripCos s.k) y)^2)*s.A i x ∧
    (∫ y in Ioo (0:ℝ) 1,(2*y-1)*s.P 1 i (stripCoordinates s.a s.b (x,y)))=
      (2*Real.cos (s.k/2)-2*(∫ y in Ioo (0:ℝ) 1,stripCos s.k y))*s.A i x
  hW:∀ᵐ x ∂volume.restrict s.J,s.A 0 x*B 1 x-s.A 1 x*B 0 x=0
theorem strip_profiles_exist (s:StripLimitData):Nonempty (StripProfiles s) := by
  obtain ⟨η,hη,hηc,hηS,hηm⟩:=strip_reference_test s.kBounds.1 s.kBounds.2
  let X (i:Fin 2) (p:ℝ×ℝ):=s.P 0 i (stripCoordinates s.a s.b p)
  let Y (i:Fin 2) (p:ℝ×ℝ):=s.P 1 i (stripCoordinates s.a s.b p)
  let Z (i:Fin 2) (p:ℝ×ℝ):=X i p+s.a*Y i p
  have hXm (i:Fin 2):Measurable (X i):=(Lp.stronglyMeasurable (s.P 0 i)).measurable.comp (stripCoordinates s.a s.b).measurable
  have hYm (i:Fin 2):Measurable (Y i):=(Lp.stronglyMeasurable (s.P 1 i)).measurable.comp (stripCoordinates s.a s.b).measurable
  have hXL (i:Fin 2):MemLp (X i) 2 volume:=(Lp.memLp (s.P 0 i)).comp_measurePreserving (strip_coordinates_preserving s.a s.b)
  have hYL (i:Fin 2):MemLp (Y i) 2 volume:=(Lp.memLp (s.P 1 i)).comp_measurePreserving (strip_coordinates_preserving s.a s.b)
  have hZm (i:Fin 2):Measurable (Z i):=(hXm i).add (measurable_const.mul (hYm i))
  have hZL (i:Fin 2):MemLp (Z i) 2 volume:=(hXL i).add ((hYL i).const_mul s.a)
  have hTest (i:Fin 2):StripMomentTests s.J (s.A i) (stripCosCut s.k) (Z i) (Y i):=by
    apply strip_moment_tests_of_pairings s.J s.a s.b s.k (s.V i) (fun j=>s.P j i) (s.hRank i)
    intro g ψ hg hgc hgS hψ hψc hψS
    exact strip_weak_pairings s.K s.β s.hβ s.J s.a s.b s.hS s.hRoof s.hFloor
      (fun n=>localizedLift (s.K n) (s.β n) (s.hβ n) (s.u n i)) (s.V i) (fun j=>s.P j i) (s.hV i) (fun j=>s.hP j i)
      hg hgc hgS hψ hψc hψS
  let B (i:Fin 2):=productMoment (Z i) η
  have hBm (i:Fin 2):Measurable (B i):=by
    unfold B productMoment
    exact (((hη.continuous.measurable.comp measurable_snd).mul (hZm i)).stronglyMeasurable.integral_prod_right').measurable
  have hBL (i:Fin 2):MemLp (B i) 2 volume:=product_moment_memLp (hZm i) (hZL i).integrable_sq hη.continuous.measurable (hη.continuous.memLp_of_hasCompactSupport hηc)
  have hW (i:Fin 2):IntervalWeakDerivative s.J (s.A i) (B i):=strip_moment_weak_derivative s.J (s.A i) (stripCosCut s.k) (Z i) (Y i) (hZm i) (hZL i) (hTest i) hη hηc hηS hηm
  have hMom (i:Fin 2):=strip_physical_moments s.J s.Jopen (s.A i) (B i) s.a s.k (X i) (Y i) (hXm i) (hXL i) (hYm i) (hYL i) (s.hALp i) (hBL i) (hW i) (hTest i)
  refine ⟨⟨B,hBm,hBL,hW,hMom,?_⟩⟩
  apply strip_wronskian_zero s.J s.Jopen s.a s.b s.k s.kBounds.1 s.kBounds.2 s.V (s.P 0) s.A B s.hAmeas s.hALp hBL s.hRank
  · intro i
    filter_upwards [hMom i] with x hx hJ
    exact (hx hJ).1
  · intro g hg hgc hgS
    exact global_flux_limit_zero s.K s.β s.hβ s.E s.u s.hEigen s.hMass s.hGap s.V (s.P 0) s.hV (fun i=>s.hP 0 i) s.Cnonneg s.hBound hg hgc
#print axioms strip_profiles_exist
end RobinFull
