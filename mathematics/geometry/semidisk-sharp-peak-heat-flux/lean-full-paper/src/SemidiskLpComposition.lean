import SemidiskLpMultipliers
noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem boundedMul_limit (c:ℕ→Point→ℝ) (d:Point→ℝ)
    (hc:∀ n,AEStronglyMeasurable (c n) volume) (hd:AEStronglyMeasurable d volume)
    (C:ℝ) (hC:0≤C) (h:∀ n,∀ᵐ z ∂(volume:Measure Point),|c n z|≤C)
    (hD:∀ᵐ z ∂(volume:Measure Point),|d z|≤C)
    (hl:∀ᵐ z ∂(volume:Measure Point),Tendsto (fun n=>c n z) atTop (𝓝 (d z)))
    (g:ℕ→Lp E 2 (volume:Measure Point)) (v:Lp E 2 (volume:Measure Point))
    (hg:Tendsto g atTop (𝓝 v)) :
    Tendsto (fun n=>boundedMul (c n) (hc n) C hC (h n) (g n)) atTop (𝓝 (boundedMul d hd C hC hD v)) := by
  let a(n:ℕ):=boundedMul (c n) (hc n) C hC (h n) (g n)
  let b(n:ℕ):=boundedMul (c n) (hc n) C hC (h n) v
  let y:=boundedMul d hd C hC hD v
  have hb:=boundedMul_fixed_limit c d hc hd C hC h hD hl v
  have hg0:Tendsto (fun n=>C*‖g n-v‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hg).const_mul C
  have hab:Tendsto (fun n=>‖a n-b n‖) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg0 (fun n=>norm_nonneg _) 
    intro n
    change ‖boundedMul (c n) (hc n) C hC (h n) (g n)-boundedMul (c n) (hc n) C hC (h n) v‖≤_
    rw [boundedMul_sub]
    exact boundedMul_norm_le _ _ _ _ _ _
  have hby:=tendsto_iff_norm_sub_tendsto_zero.mp hb
  have H0:Tendsto (fun n=>‖a n-b n‖+‖b n-y‖) atTop (𝓝 0) := by simpa using hab.add hby
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H0 (fun n=>norm_nonneg _)
  intro n
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

def scalarCompose (ψ:ℝ→ℝ) (hψ:Continuous ψ) (C:ℝ) (hC:0≤C)
    (hLip:∀ x y,|ψ x-ψ y|≤C*|x-y|) (hz:ψ 0=0) (g:PlaneMass) : PlaneMass :=
  let M:MemLp (ψ ∘ g) 2 (volume:Measure Point) :=
    ((Lp.memLp g).const_smul C).mono (hψ.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g)) (by
      filter_upwards with z
      have H:=hLip (g z) 0
      rw [hz,sub_zero,sub_zero] at H
      change |ψ (g z)|≤_
      rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hC]
      exact H)
  M.toLp _

theorem scalarCompose_ae (ψ:ℝ→ℝ) (hψ:Continuous ψ) (C:ℝ) (hC:0≤C)
    (hLip:∀ x y,|ψ x-ψ y|≤C*|x-y|) (hz:ψ 0=0) (g:PlaneMass) :
    (scalarCompose ψ hψ C hC hLip hz g:Point→ℝ)=ᵐ[(volume:Measure Point)] ψ ∘ g := by
  unfold scalarCompose
  exact MemLp.coeFn_toLp _

theorem scalarCompose_dist (ψ:ℝ→ℝ) (hψ:Continuous ψ) (C:ℝ) (hC:0≤C)
    (hLip:∀ x y,|ψ x-ψ y|≤C*|x-y|) (hz:ψ 0=0) (g v:PlaneMass) :
    ‖scalarCompose ψ hψ C hC hLip hz g-scalarCompose ψ hψ C hC hLip hz v‖≤C*‖g-v‖ := by
  have H:‖scalarCompose ψ hψ C hC hLip hz g-scalarCompose ψ hψ C hC hLip hz v‖≤‖C • (g-v)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (scalarCompose ψ hψ C hC hLip hz g) (scalarCompose ψ hψ C hC hLip hz v),
      scalarCompose_ae ψ hψ C hC hLip hz g,scalarCompose_ae ψ hψ C hC hLip hz v,
      Lp.coeFn_smul C (g-v),Lp.coeFn_sub g v] with z h0 h1 h2 h3 h4
    rw [h0,h3]
    change |scalarCompose ψ hψ C hC hLip hz g z-scalarCompose ψ hψ C hC hLip hz v z|≤‖C • (g-v) z‖
    rw [h1,h2,h4,norm_smul,Real.norm_eq_abs,abs_of_nonneg hC,Real.norm_eq_abs]
    exact hLip _ _
  simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg hC] using H

theorem scalarCompose_continuous (ψ:ℝ→ℝ) (hψ:Continuous ψ) (C:ℝ) (hC:0≤C)
    (hLip:∀ x y,|ψ x-ψ y|≤C*|x-y|) (hz:ψ 0=0) :
    Continuous (scalarCompose ψ hψ C hC hLip hz) := by
  apply (show LipschitzWith ⟨C,hC⟩ (scalarCompose ψ hψ C hC hLip hz) from
    LipschitzWith.of_dist_le_mul (fun x y=>by simpa only [dist_eq_norm,NNReal.coe_mk] using scalarCompose_dist ψ hψ C hC hLip hz x y)).continuous

#print axioms boundedMul_limit
#print axioms scalarCompose_dist
#print axioms scalarCompose_continuous
end SemidiskPhysical
