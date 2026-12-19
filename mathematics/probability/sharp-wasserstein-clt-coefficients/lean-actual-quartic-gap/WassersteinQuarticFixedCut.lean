import WassersteinQuarticSupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace HermiteGap

structure CutFlow (T : ℕ → Plane → Plane) (W : Plane → E2) : Prop where
  meas : ∀ n, Measurable (T n)
  pres : ∀ᶠ n in atTop, MeasurePreserving (T n) gaussian2 gaussian2
  bound : ∃ B≥0, ∀ᶠ n in atTop, ∀ z : Plane,
    |(T n z).1-z.1|≤B*scale (n+1) ∧ |(T n z).2-z.2|≤B*scale (n+1)
  fix : ∃ R≥0, ∀ᶠ n in atTop, ∀ z : Plane, (|z.1| > R ∨ |z.2| > R) → T n z=z
  limit : Tendsto (fun n => eLpNorm (driftVelocity T n-W) 4 gaussian2) atTop (𝓝 0)

def quarticBeta := hermiteA/64

theorem quartic_beta_pos : 0 < quarticBeta := by unfold quarticBeta hermiteA; positivity

def scaledCutJet (f g : ℝ → ℝ) (z : Plane) : E2 :=
  E2mk (quarticBeta*jetPhysX f g z) (quarticBeta*jetPhysY f g z)

theorem make_cut_flow (f g : ℝ→ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hdf : Continuous (deriv f)) (hdg : Continuous (deriv g)) (δ : ℝ) (hδ : 0<δ) (hδ' : δ<1/2)
    (hfs : ∀ x∉Ioo δ (1-δ), f x=0) (hgs : ∀ x∉Ioo δ (1-δ), g x=0) :
    CutFlow (physicalSequence f g hf hg quarticBeta) (scaledCutJet f g) := by
  obtain ⟨⟨M,hM⟩,⟨Lf,hLf⟩,_⟩ := core_compact_bounds _ hf hdf hfs
  obtain ⟨⟨N,hN⟩,⟨Lg,hLg⟩,_⟩ := core_compact_bounds _ hg hdg hgs
  obtain ⟨pres, bound, fix⟩ := physicalSequence_bounds f g hf hg quarticBeta δ
    (max M N) quartic_beta_pos hδ (by linarith) (max Lf Lg)
    (hLf.weaken (le_max_left _ _)) (hLg.weaken (le_max_right _ _))
    (fun x => (hM x).trans (le_max_left _ _)) (fun x => (hN x).trans (le_max_right _ _)) hfs hgs
  obtain ⟨B,B0,hB⟩ := bound
  exact ⟨physicalSequence_meas f g hf hg quarticBeta,pres,⟨B,B0,hB⟩,fix,
    sequence_drift_Lp f g hf hg hdf hdg quarticBeta quartic_beta_pos
      4 (by norm_num) (by simp) B B0 hB⟩

theorem cut_flow_tendsto (B : ℕ → Plane → Plane) (V : Plane → E2) (h : CutFlow B V)
    (z : Plane) : Tendsto (fun n => B n z) atTop (𝓝 z) := by
  obtain ⟨D,hD,H⟩ := h.bound
  change Tendsto (fun n => B n z) atTop (𝓝 (z.1,z.2))
  rw [nhds_prod_eq,tendsto_prod_iff']
  have D0 : Tendsto (fun n => D*scale (n+1)) atTop (𝓝 0) := by
    simpa using (scale_tendsto_zero.comp (tendsto_add_atTop_nat 1)).const_mul D
  constructor
  · rw [← tendsto_sub_nhds_zero_iff]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (.of_forall fun _ => abs_nonneg _)
      (H.mono fun n hn => (hn z).1) D0
  · rw [← tendsto_sub_nhds_zero_iff]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (.of_forall fun _ => abs_nonneg _)
      (H.mono fun n hn => (hn z).2) D0

theorem cut_flow_compose (A B : ℕ→Plane→Plane) (U V : Plane→E2)
    (ha : CutFlow A U) (hb : CutFlow B V) (Vm : Measurable V)
    (uX uY : Plane → ℝ) (ux : Continuous uX) (uy : Continuous uY)
    (ue : ∀ z, U z = E2mk (uX z) (uY z))
    (M : ℝ) (M0 : 0≤M) (ub : ∀ z, |uX z|≤M ∧ |uY z|≤M) :
    CutFlow (fun n => A n ∘ B n) (U+V) := by
  refine ⟨fun n => (ha.meas n).comp (hb.meas n), ?_, ?_, ?_,
    drift_L4_compose A B ha.meas hb.meas hb.pres U V Vm uX uY ux uy ue M M0 ub
      (cut_flow_tendsto B V hb) ha.limit hb.limit⟩
  · filter_upwards [ha.pres,hb.pres] with n na nb
    exact na.comp nb
  · obtain ⟨a,a0,A0⟩ := ha.bound
    obtain ⟨b,b0,B0⟩ := hb.bound
    refine ⟨a+b,by positivity,?_⟩
    filter_upwards [A0,B0] with n an bn z
    have aux (x y w : ℝ) (hx : |x-y|≤a*scale (n+1)) (hy : |y-w|≤b*scale (n+1)) :
        |x-w|≤(a+b)*scale (n+1) := by
      rw [show x-w = (x-y)+(y-w) by ring, add_mul]
      exact (abs_add_le _ _).trans (add_le_add hx hy)
    exact ⟨aux _ _ _ (an (B n z)).1 (bn z).1,aux _ _ _ (an (B n z)).2 (bn z).2⟩
  · obtain ⟨a,a0,A0⟩ := ha.fix
    obtain ⟨b,b0,B0⟩ := hb.fix
    refine ⟨max a b,a0.trans (le_max_left _ _),?_⟩
    filter_upwards [A0,B0] with n an bn z hz
    have H (k : ℝ) (hk : k ≤ max a b) : |z.1| > k ∨ |z.2| > k :=
      hz.imp (fun h => hk.trans_lt h) (fun h => hk.trans_lt h)
    exact (show A n (B n z) = z by rw [bn z (H b (le_max_right _ _)),an z (H a (le_max_left _ _))])

end HermiteGap
