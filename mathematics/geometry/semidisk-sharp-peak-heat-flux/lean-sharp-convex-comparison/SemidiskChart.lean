import SemidiskBlowup
import SemidiskGreenPolar
import SemidiskSharpPair

noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory Metric
open scoped Topology NNReal

def scaledJ (k r : ℝ) := j1 (k*r)
def scaledJ₁ (k r : ℝ) := k*j1p (k*r)
def radialPotential (k r : ℝ) := k^2*r-r⁻¹

theorem scaledJ_hasDeriv (k r : ℝ) : HasDerivAt (scaledJ k) (scaledJ₁ k r) r := by
  unfold scaledJ scaledJ₁
  convert (j1_hasDeriv (k*r)).comp r ((hasDerivAt_id r).const_mul k) using 1 <;> ring

theorem scaledJ₁_besselFlux {k r : ℝ} (hk : 0<k) (hr : 0<r) :
    HasDerivAt (fun t=>t*scaledJ₁ k t) (-radialPotential k r*scaledJ k r) r := by
  have H := (j1p_hasDeriv (k*r)).comp r ((hasDerivAt_id r).const_mul k)
  have HH := ((hasDerivAt_id r).const_mul k).mul H
  have h := j1_ode (k*r)
  unfold scaledJ₁ scaledJ radialPotential
  convert HH using 1
  · ext x; simp only [Function.comp_apply, id_eq,Pi.mul_apply]; ring
  · simp only [id_eq,one_mul,Function.comp_apply]
    field_simp
    nlinarith only [h]

def cartesianAngularTest (φ : ℝ→ℝ) (p : Point) : ℝ :=
  if 0<p.2 then φ (radius p)*p.2/radius p else 0

theorem cartesianAngularTest_nonneg (φ : ℝ→ℝ) (hφ : ∀ r,0≤φ r) (p : Point) :
    0≤cartesianAngularTest φ p := by
  unfold cartesianAngularTest
  split
  · exact div_nonneg (mul_nonneg (hφ _) (le_of_lt ‹0<p.2›)) (radius_nonneg _)
  · exact le_rfl

structure ChartGreenData (U : Point→ℝ) (k j : ℝ) (Dr Dθ : ℝ→ℝ→ℝ) where
  boundarySource : Measure Point
  hMeas : ∀ r,Measurable (Dr r)
  radialChain : ∀ᵐ r ∂(volume.restrict (Ioo 0 (j/k))),
    ∀ᵐ θ ∂(volume.restrict (Ioo (0:ℝ) Real.pi)),
      HasDerivAt (fun t=>valuePolar U t θ) (Dr r θ) r
  angularChain : ∀ᵐ r ∂volume, ∀ᵐ θ ∂(volume.restrict (Ioo (0:ℝ) Real.pi)),
    HasDerivAt (fun s=>valuePolar U r s) (Dθ r θ) θ
  angularLip : ∀ r,∃ C : ℝ≥0,LipschitzWith C (fun θ=>valuePolar U r θ*Real.cos θ)
  angularInt : ∀ᵐ r ∂volume,
    IntegrableOn (fun θ=>Dθ r θ*Real.cos θ) (Ioo (0:ℝ) Real.pi) volume
  weak : ∀ a b p q,0<a → a<b → b≤p → p<q → q<j/k →
    let φ (r : ℝ) := scaledJ k r*radialTrap a b p q r
    let φ₁ (r : ℝ) := scaledJ₁ k r*radialTrap a b p q r + scaledJ k r*stepDerivative a b p q r
    let ν := volume.prod (volume.restrict (Ioo (0:ℝ) Real.pi))
    Integrable (fun z : Point=> -(z.1*φ₁ z.1)*(Dr z.1 z.2*Real.sin z.2)) ν ∧
      Integrable (fun z : Point=> -(φ z.1/z.1)*(Dθ z.1 z.2*Real.cos z.2)) ν ∧
      Integrable (fun z : Point=> (k^2*z.1*φ z.1)*(valuePolar U z.1 z.2*Real.sin z.2)) ν ∧
      (∫ y,cartesianAngularTest φ y ∂boundarySource) = ∫ z : Point, -(z.1*φ₁ z.1)*(Dr z.1 z.2*Real.sin z.2)+
        -(φ z.1/z.1)*(Dθ z.1 z.2*Real.cos z.2)+
        (k^2*z.1*φ z.1)*(valuePolar U z.1 z.2*Real.sin z.2) ∂ν

/-- The shape-specific weak test and boundary blow-up are both derived by
the upstream lemmas. The residual regularity readouts below are integrability
and Lipschitz controls only, not Wronskian positivity or radial comparison. -/
theorem actual_chart_angular_comparison (U : Point→ℝ) {C : ℝ≥0}
    (hU : LipschitzWith C U) {k j g : ℝ} (hk : 0<k) (hj : 0<j)
    (hFirst : ∀ t∈Ioo 0 j,0<j1 t)
    (hBelow : ∀ z : Point,z.2≤0 → U z=0)
    (Dr Dθ : ℝ→ℝ→ℝ) (green : ChartGreenData U k j Dr Dθ)
    (hFlat : ∀ ε>0,∀ᶠ r : ℝ in 𝓝[>] 0,∀ θ∈Ioo (0:ℝ) Real.pi,
      |U (r*Real.cos θ,r*Real.sin θ)/r-g*Real.sin θ|≤ε)
    (hLip : ∀ a∈Ioo (0:ℝ) (j/k),∀ b∈Ioo (0:ℝ) (j/k),a≤b →
       ∃ C : ℝ≥0,LipschitzOnWith C (fun r=>angularMoment U r/scaledJ k r) (Icc a b))
    (hProd : ∀ a b p q,0<a → a<b → b≤p → p<q → q<j/k →
      ∃ C : ℝ≥0,LipschitzWith C
        (fun r=>r*scaledJ₁ k r*angularMoment U r*radialTrap a b p q r))
    (hWI : LocallyIntegrable (angularW (angularMoment U) (scaledJ k) (radialDerivativeMoment Dr)
      (scaledJ₁ k)) volume)
    (hNear : ∀ ε>0,∃ δ>0,δ<j/k ∧ ∀ᵐ r ∂(volume.restrict (Ioo (0:ℝ) δ)),
      |angularW (angularMoment U) (scaledJ k) (radialDerivativeMoment Dr) (scaledJ₁ k) r|≤ε)
    (hInt : ∀ a b p q,0<a → a<b → b≤p → p<q → q<j/k →
       let A := angularMoment U
       let A₁ := radialDerivativeMoment Dr
       let J := scaledJ k
       let J₁ := scaledJ₁ k
       let c := radialPotential k
       Integrable (fun r => -(r*A₁ r*(J₁ r*radialTrap a b p q r+J r*stepDerivative a b p q r))+
         c r*A r*J r*radialTrap a b p q r) ∧
       Integrable (fun r => (r*J₁ r*A₁ r-c r*J r*A r)*radialTrap a b p q r+
         r*J₁ r*A r*stepDerivative a b p q r)) :
    ∀ r∈Ioo (0:ℝ) (j/k),(Real.pi*g/k)*j1 (k*r)≤angularMoment U r := by
  have hR : 0<j/k := div_pos hj hk
  let A := angularMoment U
  let A₁ := radialDerivativeMoment Dr
  let J := scaledJ k
  let J₁ := scaledJ₁ k
  let c := radialPotential k
  have hJp r (hr : r∈Ioo (0:ℝ) (j/k)) : 0<J r := by
    unfold J scaledJ
    exact hFirst _ ⟨mul_pos hk hr.1, by linarith only [(lt_div_iff₀ hk).1 hr.2, mul_comm r k]⟩
  have hAr : ∀ᵐ r ∂volume.restrict (Ioo (0:ℝ) (j/k)),HasDerivAt A (A₁ r) r := by
    filter_upwards [green.radialChain] with r hr
    exact actual_radial_moment_derivative U hU Dr r (green.hMeas r) hr
  have hAng : ∀ᵐ r ∂volume,
      (∫ θ in Ioo (0:ℝ) Real.pi,Dθ r θ*Real.cos θ)=A r := by
    filter_upwards [green.angularChain,green.angularInt] with r hD hI
    apply angular_weak_integration_by_parts U r (Dθ r) _ _ (green.angularLip r) hD hI hU.continuous
    · unfold valuePolar; rw [Real.sin_zero,mul_zero]; exact hBelow _ le_rfl
    · unfold valuePolar; rw [Real.sin_pi,mul_zero]; exact hBelow _ le_rfl
  have hWeak := weak_wronskian_algebra A J A₁ J₁ c (j/k) (by
    intro a b p q ha hab hbp hpq hq
    let φ (r : ℝ) := J r*radialTrap a b p q r
    let φ₁ (r : ℝ) := J₁ r*radialTrap a b p q r+J r*stepDerivative a b p q r
    obtain ⟨iR,iT,iU,eq⟩ := green.weak a b p q ha hab hbp hpq hq
    have hp0 : ∀ r,0≤φ r := by
      intro r
      by_cases hr : r∈Icc a q
      · exact mul_nonneg (hJp r ⟨ha.trans_le hr.1,hr.2.trans_lt hq⟩).le
          (radialTrap_nonneg hab hbp hpq _)
      · have hs : r∉tsupport (radialTrap a b p q) :=
          fun h=>hr (radialTrap_compact hab hbp hpq h)
        have h0 : radialTrap a b p q r=0 := notMem_tsupport_iff_eventuallyEq.1 hs |>.self_of_nhds
        simp [φ,h0]
    have hX : 0≤∫ y,cartesianAngularTest φ y ∂green.boundarySource :=
      integral_nonneg (cartesianAngularTest_nonneg φ hp0)
    have HG := green_angular_test U Dr Dθ φ φ₁ _ hX hAng iR iT iU eq
    refine HG.trans_eq (integral_congr_ae (ae_of_all _ fun r=>?_))
    unfold φ φ₁ c radialPotential
    ring) (by
      intro a b p q ha hab hbp hpq hq
      have hsub : Ioo a q ⊆ Ioo (0:ℝ) (j/k) := fun _ hr=>⟨ha.trans hr.1,hr.2.trans hq⟩
      exact bessel_compact_weak_ibp A A₁ J J₁ c hab hbp hpq
        (ae_restrict_of_ae_restrict_of_subset hsub hAr)
        (fun r hr=>scaledJ₁_besselFlux hk (ha.trans hr.1)) (hProd a b p q ha hab hbp hpq hq)) hInt
  have hW := wronskian_sign_from_trapezoids (angularW A J A₁ J₁) hWI (j/k) hR hNear hWeak
  have hMono := quotient_mono_of_ae_wr A J A₁ J₁ (j/k) hJp
    (fun r _=>scaledJ_hasDeriv k r) hAr hLip hW
  have hLim := angular_quotient_limit U hU.continuous k g hk hFlat
  intro r hr
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0,t∈Ioo 0 (j/k) ∧ t≤r := by
    have H : ∀ᶠ t : ℝ in 𝓝 0,t<r := Iio_mem_nhds hr.1
    filter_upwards [self_mem_nhdsWithin,H.filter_mono nhdsWithin_le_nhds] with t ht htr
    exact ⟨⟨ht,htr.trans hr.2⟩,htr.le⟩
  have hC : Real.pi*g/k≤A r/J r :=
    le_of_tendsto hLim (hs.mono fun t ht => hMono ht.1 hr ht.2)
  exact (le_div_iff₀ (hJp r hr)).1 hC

#print axioms actual_chart_angular_comparison
end SemidiskModel
