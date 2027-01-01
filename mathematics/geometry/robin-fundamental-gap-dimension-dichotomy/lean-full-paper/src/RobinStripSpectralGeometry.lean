import RobinDivergentSpectralLimits
import RobinStripGeometryExtract
import RobinStripFrontierNull
import RobinLocalizedMassSupport
import RobinLocalizedModePairReadout
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 3500000
structure StripSpectralGeometry where
  S:DivergentSpectralLimits
  J:Set ℝ
  hJ:IsOpen J
  hConv:Convex ℝ J
  hCore:Ioo (-1/4:ℝ) (1/4)⊆J
  a:ℝ
  b:ℝ
  q:ℝ→ℝ
  hqm:Measurable q
  hqc:ContinuousOn q J
  hS:∀ l t,l∈J→t∈J→∀ᶠ n in atTop,∀ x∈Icc l t,localizedAxial (S.d.s.K n) (S.d.s.β n) (S.d.s.hβ n) x∈Ioo (0:ℝ) 1
  hQ:∀ l t,l∈J→t∈J→TendstoUniformlyOn (fun n=>localizedPotential (S.d.s.K n) (S.d.s.β n) (S.d.s.hβ n)) q atTop (Icc l t)
  hRoof:∀ l t,l∈J→t∈J→TendstoUniformlyOn (fun n=>localizedRoof (S.d.s.K n) (S.d.s.β n) (S.d.s.hβ n)) (fun x=>a*x+b+1) atTop (Icc l t)
  hFloor:∀ l t,l∈J→t∈J→TendstoUniformlyOn (fun n=>localizedFloor (S.d.s.K n) (S.d.s.β n) (S.d.s.hβ n)) (fun x=>a*x+b) atTop (Icc l t)
  hOut:∀ x∉closure J,∀ A:ℝ,∃ δ>0,∀ᶠ n in atTop,Disjoint (ball x δ) (localizedSublevel (S.d.s.K n) (S.d.s.β n) (S.d.s.hβ n) A)
namespace StripSpectralGeometry
def subseq (s:StripSpectralGeometry) (φ:ℕ→ℕ) (hφ:StrictMono φ):StripSpectralGeometry:={
  s with
  S:=s.S.subseq φ hφ
  hS:=fun l t hl ht=>hφ.tendsto_atTop.eventually (s.hS l t hl ht)
  hQ:=by
    intro l t hl ht
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact hφ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp (s.hQ l t hl ht) ε hε)
  hRoof:=by
    intro l t hl ht
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact hφ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp (s.hRoof l t hl ht) ε hε)
  hFloor:=by
    intro l t hl ht
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact hφ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp (s.hFloor l t hl ht) ε hε)
  hOut:=by
    intro x hx A
    obtain ⟨δ,hδ,H⟩:=s.hOut x hx A
    exact ⟨δ,hδ,hφ.tendsto_atTop.eventually H⟩
}
theorem exists_of_spectral (s:DivergentSpectralLimits):Nonempty StripSpectralGeometry := by
  obtain ⟨φ,J,a,b,q,hφ,hJ,hConv,hCore,hqm,hqc,hS,hQ,hR,hF,hOut⟩:=strip_geometry_extract s.d.s.K s.d.s.β s.d.s.hβ s.d.s.hν
  exact ⟨⟨s.subseq φ hφ,J,hJ,hConv,hCore,a,b,q,hqm,hqc,hS,hQ,hR,hF,hOut⟩⟩
theorem hInterior (s:StripSpectralGeometry) (x:ℝ) (hx:x∈s.J):∀ᶠ n in atTop,localizedAxial (s.S.d.s.K n) (s.S.d.s.β n) (s.S.d.s.hβ n) x∈Ioo (0:ℝ) 1:=(s.hS x x hx hx).mono fun n hn=>hn x (by simp)
theorem hRoofPoint (s:StripSpectralGeometry) (x:ℝ) (hx:x∈s.J):Tendsto (fun n=>localizedRoof (s.S.d.s.K n) (s.S.d.s.β n) (s.S.d.s.hβ n) x) atTop (𝓝 (s.a*x+s.b+1)):=(s.hRoof x x hx hx).tendsto_at (by simp)
theorem hFloorPoint (s:StripSpectralGeometry) (x:ℝ) (hx:x∈s.J):Tendsto (fun n=>localizedFloor (s.S.d.s.K n) (s.S.d.s.β n) (s.S.d.s.hβ n) x) atTop (𝓝 (s.a*x+s.b)):=(s.hFloor x x hx hx).tendsto_at (by simp)
theorem hWidth (s:StripSpectralGeometry) (x:ℝ) (hx:x∈s.J):Tendsto (fun n=>localizedWidth (s.S.d.s.K n) (s.S.d.s.β n) (s.S.d.s.hβ n) x) atTop (𝓝 1):=by
  simp_rw [localized_width_eq_graphs]
  convert (s.hRoofPoint x hx).sub (s.hFloorPoint x hx) using 1 <;> ring
theorem hFreq (s:StripSpectralGeometry) (x:ℝ) (hx:x∈s.J):Tendsto (fun n=>localizedModeFrequency (s.S.d.s.K n) (s.S.d.s.β n) (s.S.d.s.hβ n) x) atTop (𝓝 s.S.k):=by
  rcases s.S.hP with ⟨h,hk⟩|⟨h,hk⟩
  · rw [hk];exact moving_frequency_finite_limit h (s.hWidth x hx)
  · rw [hk];exact moving_frequency_infty_limit h (s.hWidth x hx)
theorem hOutside (s:StripSpectralGeometry) (i:Fin 2):∀ᵐ z ∂(volume:Measure (Point 2)),euclideanX z∉s.J→s.S.d.V i z=0:=by
  have H:=physical_mass_support_sublevel s.S.d.s.K s.S.d.s.β (fun n=>s.S.d.E n i) s.S.d.s.hβ
    (fun n=>s.S.d.u n i) (fun n=>s.S.d.hEigen n i) (fun n=>s.S.d.hMass n i)
    divergent_C_nonneg (fun n=>s.S.d.hE n i) s.J s.hOut (s.S.d.V i) (s.S.d.hV i)
  filter_upwards [H,strip_frontier_ae s.J s.hJ s.hConv] with z hz hF hN
  exact hz (fun h=>hN (hF h))
end StripSpectralGeometry
#print axioms StripSpectralGeometry.exists_of_spectral
#print axioms StripSpectralGeometry.hFreq
#print axioms StripSpectralGeometry.hOutside
end RobinFull
