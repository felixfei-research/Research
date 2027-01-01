import RobinStripLimitData
import RobinStripPotentialLimit
import RobinStripPotentialReadout
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 3000000
theorem strip_local_potential_limit (s:StripLimitData) (i:Fin 2)
    {l t C:ℝ} (hlt:l<t) (hIJ:Icc l t⊆s.J) (hC:0≤C)
    {g:ℝ→ℝ} (hg:ContDiff ℝ ∞ g) (hgc:HasCompactSupport g) (hSupp:tsupport g⊆Ioo l t)
    (hS:∀ n x,x∈Icc l t→localizedAxial (s.K n) (s.β n) (s.hβ n) x∈Ioo (0:ℝ) 1)
    (hB:∀ n x,x∈Icc l t→|localizedPotential (s.K n) (s.β n) (s.hβ n) x-
        (alignedLocalizationRadius (s.K n) (s.β n))^2*(s.E n i-alignedThreshold (s.K n) (s.β n))|≤C)
    (hQ:∀ x∈Icc l t,|s.q x-s.e₀|≤C)
    (v:∀ n,H1 (alignedRobinRegion (s.K n))) (V:Lp ℝ 2 (volume:Measure (Point 2)))
    (hV:(V:Point 2→ℝ)=ᵐ[volume] stripTrialMass s.J s.a s.b s.k g)
    (hVL:Tendsto (fun n=>globalH1Mass (localizedRegion (s.K n) (s.β n) (s.hβ n)) (localizedLift (s.K n) (s.β n) (s.hβ n) (v n))) atTop (𝓝 V))
    (hMass:∀ n,let f:=fun x=>g ((x-localizedCenter (s.K n) (s.β n) (s.hβ n))/alignedLocalizationRadius (s.K n) (s.β n))/sqrt (alignedLocalizationRadius (s.K n) (s.β n)*alignedThickness (s.K n))
        let F:=localPhysicalTrial (s.K n) (s.β n) (localizedAxial (s.K n) (s.β n) (s.hβ n) l) (localizedAxial (s.K n) (s.β n) (s.hβ n) t) f
        (H1Mass (alignedRobinRegion (s.K n)) (v n):Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion (s.K n)).carrier] F):
    Tendsto (fun n=>∫ z,(alignedLocalizationRadius (s.K n) (s.β n))^2*
      (alignedFiberGround (s.K n) (s.β n) (localizedAxial (s.K n) (s.β n) (s.hβ n) (euclideanX z))-s.E n i)*
      H1Mass (localizedRegion (s.K n) (s.β n) (s.hβ n)) (localizedLift (s.K n) (s.β n) (s.hβ n) (v n)) z*
      H1Mass (localizedRegion (s.K n) (s.β n) (s.hβ n)) (localizedLift (s.K n) (s.β n) (s.hβ n) (s.u n i)) z
        ∂BulkMeasure (localizedRegion (s.K n) (s.β n) (s.hβ n)).carrier) atTop
      (𝓝 (stripCosMass s.k*(∫ x,(s.q x-s.e₀)*g x*s.A i x))) := by
  have hSupp':Function.support g⊆Icc l t:=(subset_tsupport _).trans (hSupp.trans Ioo_subset_Icc_self)
  have hs:∀ x∉Icc l t,g x=0:=fun x hx=>Function.notMem_support.mp (fun h=>hx (hSupp' h))
  have hl:l∈s.J:=hIJ ⟨le_rfl,hlt.le⟩
  have ht:t∈s.J:=hIJ ⟨hlt.le,le_rfl⟩
  have HQ (x:ℝ) (hx:x∈Icc l t):Tendsto (fun n=>localizedPotential (s.K n) (s.β n) (s.hβ n) x) atTop (𝓝 (s.q x)):=(s.hQ l t hl ht).tendsto_at hx
  have hM (n:ℕ):(H1Mass (localizedRegion (s.K n) (s.β n) (s.hβ n)) (localizedLift (s.K n) (s.β n) (s.hβ n) (v n)):Point 2→ℝ)=ᵐ[BulkMeasure (localizedRegion (s.K n) (s.β n) (s.hβ n)).carrier] localizedModeTrial (s.K n) (s.β n) (s.hβ n) g:=by
    apply localized_mode_trial_mass (s.K n) (s.hβ n) (fun _=>rfl) _ (v n) (hMass n)
    intro x hx
    have hr:=aligned_localization_radius_pos (s.K n) (s.hβ n)
    have H:g ((x-localizedCenter (s.K n) (s.β n) (s.hβ n))/alignedLocalizationRadius (s.K n) (s.β n))=0:=by
      apply Function.notMem_support.mp
      intro h
      have HH:=hSupp (subset_tsupport _ h)
      apply hx
      unfold localizedAxial
      exact ⟨by have H':=(lt_div_iff₀ hr).mp HH.1;linarith,by have H':=(div_lt_iff₀ hr).mp HH.2;linarith⟩
    rw [H,zero_div]
  have H:=strip_potential_limit s.K s.β s.hβ (fun n=>s.E n i)
    (fun n=>localizedLift (s.K n) (s.β n) (s.hβ n) (v n))
    (fun n=>localizedLift (s.K n) (s.β n) (s.hβ n) (s.u n i))
    hC g hs s.J s.a s.b s.k s.e₀ s.q s.qmeas HQ (s.hE0 i) hB hS V (s.V i) hVL (s.hV i) hV hM
  rwa [strip_potential_readout s.J s.a s.b s.k s.e₀ (s.V i) (s.A i) s.q (s.hRank i) hg.continuous.measurable (hSupp'.trans hIJ) s.qmeas
    hC hQ hs (hg.continuous.memLp_of_hasCompactSupport hgc)] at H
#print axioms strip_local_potential_limit
end RobinFull
