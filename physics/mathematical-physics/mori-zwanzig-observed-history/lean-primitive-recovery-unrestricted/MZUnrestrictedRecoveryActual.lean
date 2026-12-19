import MZUnrestrictedRecoveryUniform

open Set Filter MeasureTheory MZResidue
open scoped ENNReal Topology
noncomputable section
namespace MZFeedbackUnrestricted
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The quantitative primitive estimate and full compact-time orbit consequence after
Theorem 4, under the original Bochner-Dyson condition. No hidden-generation assumption. -/
theorem actual_primitive_recovery_and_uniform_hidden_orbit
    (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]
    (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H)
    (hgen : MZRawDyson.GeneratedBy L U) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ z,‖U t z‖≤‖z‖)
    (hPL : (datumObservedOperator L (J K)).IsClosable)
    (T : ℝ) (hT : 0<T) (g : K) (h : ℝ→(Kᗮ : Type _))
    (M : DatumDysonMotion L (J K) U T (g:H) h) :
    ∃ (Fdbk : ClosedFeedbackFamily U (J K) T (g:H)) (S : Friction → ℝ → K →L[ℂ] K) (v : ℝ→H) (k : HorizonL2 (Kᗮ : Type _) T),
      (∀ a,∀ t≥0,Fdbk.q a t=(S a t g:H)) ∧
      (∀ a, MZRawDyson.SemigroupOnPositive (S a)) ∧
      (∀ a,∀ t≥0,∀ x,‖S a t x‖≤‖x‖) ∧ Continuous v ∧
      (∀ t∈Icc 0 T,v t=M.w t) ∧
      ((k : ℝ→(Kᗮ : Type _))=ᵐ[HorizonMeasure T] MZRaw.prim h) ∧
      (∀ a t, t∈Icc 0 T →
        ‖MZRaw.prim (fun s=>(S a s g:H)) t-MZRaw.prim v t‖≤‖k‖/Real.sqrt (2*a.1)) ∧
      (∀ ε>0,∀ᶠ ρ : ℝ in atTop,∀ t∈Icc 0 T,‖(S (datumFriction ρ) t g:H)-M.w t‖<ε) := by
  obtain ⟨Fdbk,S,v,k,hqActual,hS,hcS,hv,hv0,hve,hk,hP⟩ :=
    actual_recovery_estimate K L U hgen hU hc hPL T hT g h M
  refine ⟨Fdbk,S,v,k,hqActual,hS,hcS,hv,hve,hk,hP,?_⟩
  let q := fun ρ : ℝ => fun t => (S (datumFriction ρ) t g:H)
  let A := fun ρ : ℝ => fun t =>
    K.subtypeL.comp ((S (datumFriction ρ) t).comp K.orthogonalProjection)
  have hq ρ : ContinuousOn (q ρ) (Ici 0) :=
    continuous_subtype_val.comp_continuousOn ((hS (datumFriction ρ)).1 g)
  have hq0 ρ : q ρ 0=(g:H) := by simp [q,(hS (datumFriction ρ)).2.1 g]
  have hA (ρ : ℝ) (t : ℝ) (ht : 0≤t) (z : H) : ‖A ρ t z‖≤‖z‖ :=
    (hcS (datumFriction ρ) t ht (K.orthogonalProjection z)).trans (K.norm_orthogonalProjection_apply_le z)
  have hs (ρ : ℝ) (t : ℝ) (ht : 0≤t) (s : ℝ) (hs : 0≤s) : q ρ (t+s)=A ρ t (q ρ s) := by
    change (S (datumFriction ρ) (t+s) g:H)=
      (S (datumFriction ρ) t (K.orthogonalProjection (S (datumFriction ρ) s g : H)):H)
    rw [Submodule.orthogonalProjection_mem_subspace_eq_self,
      (hS (datumFriction ρ)).2.2 t ht s hs g]
  let D := fun ρ : ℝ=>‖k‖/Real.sqrt (2*(datumFriction ρ).1)
  have hσ : Tendsto (fun ρ : ℝ=>Real.sqrt (2*(datumFriction ρ).1)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [tendsto_atTop.mp datumFriction_tendsto (b^2)] with ρ hρ
    by_contra! hh
    have hp := Real.sqrt_nonneg (2*(datumFriction ρ).1)
    have hpos : 0 < (datumFriction ρ).1 := (datumFriction ρ).2
    have hsq := Real.sq_sqrt (show 0≤2*(datumFriction ρ).1 by linarith)
    have hsqb : (Real.sqrt (2*(datumFriction ρ).1))^2 < b^2 := (sq_lt_sq₀ hp (hp.trans hh.le)).mpr hh
    nlinarith
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa [D,div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hσ).const_mul ‖k‖
  intro ε hε
  filter_upwards [contractive_orbits_uniform_of_primitive T hT (g:H) q A hq hq0 hA hs
    v hv hv0 D hD (fun a t ht=>hP (datumFriction a) t ht) ε hε] with ρ hρ t ht
  rw [←hve t ht]
  exact hρ t ht

#print axioms actual_primitive_recovery_and_uniform_hidden_orbit
end MZFeedbackUnrestricted
