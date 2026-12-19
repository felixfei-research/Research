import QMCBooleanCoordinates
import Mathlib.Analysis.Convex.Topology
open Set Filter
open scoped Topology
namespace QMCFinite
noncomputable section

/-- The exact two compact estimates used in the perturbative path argument. -/
def CompactControl (Ω : Set Config) (u : ℝ→Config→ℝ) (base deriv : Config→ℝ) : Prop :=
  ∀ K : Set Config, IsCompact K → K⊆Ω → ∀ ε>0,
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ x∈K, |u g x-base x-g*deriv x|≤g*ε

def CompactConvergence (Ω : Set Config) (u : ℝ→Config→ℝ) (base : Config→ℝ) : Prop :=
  ∀ K : Set Config, IsCompact K → K⊆Ω → ∀ ε>0,
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ x∈K, |u g x-base x|≤ε

theorem path_under_compact_convergence (Ω : Set Config) (u : ℝ→Config→ℝ)
    (base : Config→ℝ) (hbc : Continuous base) (h0 : CompactConvergence Ω u base)
    {x y : Config} (h : JoinedIn (Ω∩minus base) x y) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, JoinedIn (minus (u g)) x y := by
  let K := range h.somePath
  have hK : IsCompact K := isCompact_range h.somePath.continuous
  have hsub : K⊆Ω∩minus base := fun _ ⟨t, ht⟩ => ht ▸ h.somePath_mem t
  obtain ⟨m,hm,hmax⟩ := hK.exists_isMaxOn ⟨_,⟨0,rfl⟩⟩ hbc.continuousOn
  have hm0 : base m < 0 := (hsub hm).2
  filter_upwards [h0 K hK (fun _ hz => (hsub hz).1) (-base m/2) (by linarith)] with g hg
  refine ⟨h.somePath,fun t => ?_⟩
  have ht : h.somePath t ∈ K := mem_range_self _
  change u g (h.somePath t) <0
  linarith [(isMaxOn_iff.mp hmax) _ ht,(abs_le.mp (hg _ ht)).2]

theorem local_exchange_path (Ω : Set Config) (φ : Spin→ℝ) (u : ℝ→Config→ℝ)
    (d : Config→ℝ) (gchart : ℝ × ℝ → Config) (hC : Continuous gchart)
    (hd : ContinuousAt d (gchart (0,0))) (hd0 : d (gchart (0,0))<0)
    {r : ℝ} (hr : 0<r) (h1 : CompactControl Ω u (oldWave φ) d)
    (hchart : ∀ s t, |s|≤r → |t|≤r →
      gchart (s,t)∈Ω ∧ φ (gchart (s,t)).1=s ∧ φ (gchart (s,t)).2=t) :
    ∃ x y, x∈Ω ∧ y∈Ω ∧ x∈oldLabel φ true false ∧ y∈oldLabel φ false true ∧
      ∀ᶠ g : ℝ in 𝓝[>] 0, JoinedIn (minus (u g)) x y := by
  let γ := fun s : ℝ => gchart (s,-s)
  have hγ : Continuous γ := hC.comp (continuous_id.prodMk continuous_neg)
  have hdc : ContinuousAt (fun s => d (γ s)) 0 :=
    (show ContinuousAt d (γ 0) by simpa [γ] using hd).comp hγ.continuousAt
  have hneg : d (γ 0)<0 := by simpa [γ] using hd0
  let b := - d (γ 0)/4
  have hb : 0<b := by dsimp [b]; linarith
  obtain ⟨ρ,hρ,hρbound⟩ := Metric.continuousAt_iff.mp hdc b hb
  let a := min (r/2) (ρ/2)
  have ha : 0<a := lt_min (by positivity) (by positivity)
  have har : a≤r := (min_le_left _ _).trans (by linarith)
  have haρ : a<ρ := (min_le_right _ _).trans_lt (by linarith)
  have hD (s : ℝ) (hs : s∈Icc (-a) a) : d (γ s)≤ -2*b := by
    have hh := hρbound (x:=s) (by rw [Real.dist_eq,sub_zero]; exact (abs_le.mpr hs).trans_lt haρ)
    have hB := (abs_lt.mp (by simpa [Real.dist_eq] using hh)).2
    dsimp [b] at hB ⊢
    linarith
  let K := γ '' Icc (-a) a
  have hK : IsCompact K := isCompact_Icc.image hγ
  have hg (s : ℝ) (hs : s∈Icc (-a) a) :
      γ s∈Ω ∧ φ (γ s).1=s ∧ φ (γ s).2= -s :=
    hchart s (-s) ((abs_le.mpr hs).trans har) (by rw [abs_neg]; exact (abs_le.mpr hs).trans har)
  have hIm : K⊆Ω := by
    intro z hz
    obtain ⟨s,hs,he⟩ := hz
    exact he ▸ (hg s hs).1
  have hPa : a∈Icc (-a) a := ⟨by linarith,le_rfl⟩
  have hMa : -a∈Icc (-a) a := ⟨le_rfl,by linarith⟩
  refine ⟨γ a,γ (-a),(hg a hPa).1,(hg (-a) hMa).1,?_,?_,?_⟩
  · change (0<φ (γ a).1)∧φ (γ a).2<0
    rw [(hg a hPa).2.1,(hg a hPa).2.2]
    exact ⟨ha,neg_lt_zero.mpr ha⟩
  · change (φ (γ (-a)).1<0)∧0<φ (γ (-a)).2
    rw [(hg (-a) hMa).2.1,(hg (-a) hMa).2.2,neg_neg]
    exact ⟨neg_lt_zero.mpr ha,ha⟩
  · filter_upwards [h1 K hK hIm b hb,self_mem_nhdsWithin] with g hErr hgpos
    have hsub : K ⊆ minus (u g) := by
      rintro x ⟨s,hs,rfl⟩
      have hEq : oldWave φ (γ s)= -(s^2) := by unfold oldWave; rw [(hg s hs).2.1,(hg s hs).2.2]; ring
      have hr := (abs_le.mp (hErr (γ s) ⟨s,hs,rfl⟩)).2
      change u g (γ s)<0
      rw [hEq] at hr
      have hg0 : 0<g := hgpos
      have hD' := mul_le_mul_of_nonneg_left (hD s hs) hg0.le
      nlinarith only [hr,hD',mul_pos hg0 hb,sq_nonneg s]
    have hPath : IsPathConnected K := (convex_Icc _ _).isPathConnected ⟨a,hPa⟩ |>.image hγ
    exact (hPath.joinedIn _ ⟨a,hPa,rfl⟩ _ ⟨-a,hMa,rfl⟩).mono hsub
end
end QMCFinite
