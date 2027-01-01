import RobinMovingDirichletLower
import RobinMovingDirichletUpper
import RobinTrialH1Bound
import RobinHausdorffRadialConvergence
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1200000
theorem moving_dirichlet_eigenvalue_converges (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hd : 0<dim) (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator K z)))
    (hInside : ∀ C : Set (Point dim),IsCompact C→C⊆K.carrier→∀ᶠ n in atTop,C⊆(D n).carrier)
    {c : Point dim} {r R : ℝ} (hr : 0<r) (hR : 0≤R)
    (hb : ∀ n,ball c r⊆(D n).carrier) (hb₀ : ball c r⊆K.carrier)
    (hRadius : ∀ n z,z∈(D n).carrier→‖z-c‖≤R) (hRadius₀ : ∀ z∈K.carrier,‖z-c‖≤R)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    {β : ℕ→ℝ} (hβ : Tendsto β atTop atTop) (hβ0 : ∀ n,0≤β n)
    (k : ℕ) :
    Tendsto (fun n=>robinEigenvalue (⟨D n,c,hb n (mem_ball_self hr)⟩ : CenteredRegion dim) (β n) k) atTop
      (𝓝 (robinDirichletEigenvalue (⟨K,c,hb₀ (mem_ball_self hr)⟩ : CenteredRegion dim) k)) := by
  let C (n : ℕ) : CenteredRegion dim := ⟨D n,c,hb n (mem_ball_self hr)⟩
  let C₀ : CenteredRegion dim := ⟨K,c,hb₀ (mem_ball_self hr)⟩
  let L := robinDirichletEigenvalue C₀ k
  change Tendsto (fun n=>robinEigenvalue (C n) (β n) k) atTop (𝓝 L)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hUpper : ∀ᶠ n in atTop,robinEigenvalue (C n) (β n) k≤L+ε/2 :=
    moving_dirichlet_eigenvalue_upper A D K hd hDA hKA hD hInside hr hR hb hb₀ hRadius hRadius₀ h hβ0 k (by linarith)
  have hLower : ∀ᶠ n in atTop,L-ε/2≤robinEigenvalue (C n) (β n) k := by
    by_contra H
    have hfreq : ∃ᶠ n in atTop,robinEigenvalue (C n) (β n) k<L-ε/2 := by
      simpa only [Filter.Frequently,not_lt] using H
    obtain ⟨φ,hφ,hbad⟩:=extraction_of_frequently_atTop hfreq
    have hD' : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D (φ n)) z) atTop (𝓝 (ambientIndicator K z)) :=
      hD.mono fun z hz=>hz.comp hφ.tendsto_atTop
    have hInside' (C : Set (Point dim)) (hc : IsCompact C) (hCK : C⊆K.carrier) :
        ∀ᶠ n in atTop,C⊆(D (φ n)).carrier := hφ.tendsto_atTop.eventually (hInside C hc hCK)
    let C' (n : ℕ) : CenteredRegion dim:=C (φ n)
    have hE0 : 0≤L-ε/2 := (robin_eigenvalue_nonnegative (C' 0) (hβ0 (φ 0)) k).trans (hbad 0).le
    have H (n : ℕ) : RobinPhysicalTrial (C' n) (β (φ n)) (L-ε/2) (k+1):=
      (robin_physical_trial_iff (C' n) (hβ0 (φ n)) k hE0).2 (hbad n).le
    choose u hu hq using H
    have hM (n : ℕ) (i : Fin (k+1)) : ‖u n i‖≤1+(L-ε/2):=
      robin_trial_H1_bound (C' n) (hβ0 (φ n)) hE0 (u n) (hu n) (hq n) i
    have H' := moving_dirichlet_trial_lower A (D ∘ φ) K (fun n=>hDA (φ n)) hKA hD' hInside'
      hr hR (fun n=>hb (φ n)) hb₀ (fun n=>hRadius (φ n)) hRadius₀ (h.comp hφ.tendsto_atTop)
      (hβ.comp hφ.tendsto_atTop) (fun n=>hβ0 (φ n)) u (1+(L-ε/2)) hM hu hq
    have HH := (robin_dirichlet_trial_iff C₀ k hE0).1 H'
    change L≤L-ε/2 at HH
    linarith
  filter_upwards [hUpper,hLower] with n hn1 hn2
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩
#print axioms moving_dirichlet_eigenvalue_converges
end RobinFull
