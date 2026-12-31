import SemidiskNonnegativeGround
noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem nonnegative_ground {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty) :
    ∃ u:H10 Ω,‖mass Ω u‖=1 ∧ ‖grad Ω u‖^2=firstLambda Ω ∧
      (∀ᵐ z ∂(volume:Measure Point),0≤mass Ω u z) ∧
      ∀ v:H10 Ω,⟪grad Ω v,grad Ω u⟫_ℝ=firstLambda Ω*⟪mass Ω v,mass Ω u⟫_ℝ := by
  have hp:=mass_pos_norm ho hn
  obtain ⟨x,hx,hmax,hpos⟩:=nonnegative_max_vector ho hb hn
  have hg:=endo_gram_max_vector (mass Ω) hx hmax
  let u:H10 Ω := ‖mass Ω‖⁻¹ • x
  have hu:‖mass Ω u‖=1 := by
    dsimp [u]
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),hmax,inv_mul_cancel₀ hp.ne']
  have he (v:H10 Ω) : ⟪grad Ω v,grad Ω x⟫_ℝ=firstLambda Ω*⟪mass Ω v,mass Ω x⟫_ℝ := by
    have H:=endo_gram_inner (mass Ω) v x
    rw [hg,real_inner_smul_right,graph_inner] at H
    have hq:‖mass Ω‖^2≠0:=pow_ne_zero _ hp.ne'
    unfold firstLambda
    field_simp [hq]
    nlinarith only [H]
  have heu (v:H10 Ω) : ⟪grad Ω v,grad Ω u⟫_ℝ=firstLambda Ω*⟪mass Ω v,mass Ω u⟫_ℝ := by
    dsimp [u];rw [map_smul,map_smul,real_inner_smul_right,real_inner_smul_right,he]
    ring
  refine ⟨u,hu,?_,?_,heu⟩
  · have H:=heu u
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hu,one_pow,mul_one] at H
    exact H
  · change ∀ᵐ z ∂(volume:Measure Point),0≤mass Ω (‖mass Ω‖⁻¹ • x) z
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (‖mass Ω‖⁻¹) (mass Ω x),hpos] with z hz hp'
    rw [hz];exact mul_nonneg (inv_nonneg.mpr hp.le) hp'

def WeakGround {Ω:Set Point} (u:H10 Ω) : Prop :=
  ‖mass Ω u‖=1 ∧ (∀ᵐ z ∂(volume:Measure Point),0≤mass Ω u z) ∧
  ∀ v:H10 Ω,⟪grad Ω v,grad Ω u⟫_ℝ=firstLambda Ω*⟪mass Ω v,mass Ω u⟫_ℝ

theorem weakGround_exists {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty) :
    ∃ u:H10 Ω,WeakGround u := by
  obtain ⟨u,hm,hg,hpos,he⟩:=nonnegative_ground ho hb hn
  exact ⟨u,hm,hpos,he⟩

theorem contDiff_partial {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (i:Fin 2) :
    ContDiff ℝ ∞ (fun z=>fderiv ℝ f z (axis i)) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

def planarLaplacian (f:Point→ℝ) (z:Point) : ℝ :=
  ∑ i : Fin 2,fderiv ℝ (fun w=>fderiv ℝ f w (axis i)) z (axis i)

theorem weakGround_distribution {Ω:Set Point} (u:H10 Ω) (hu:WeakGround u)
    (φ:Point→ℝ) (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ) (hs:tsupport φ⊆Ω) :
    (∫ z,mass Ω u z*(planarLaplacian φ z+firstLambda Ω*φ z))=0 := by
  let v:=smoothGraph φ hφ hc hs
  have H:=hu.2.2 v
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def] at H
  have hm : (∫ z,⟪mass Ω v z,mass Ω u z⟫_ℝ)=∫ z,φ z*mass Ω u z := by
    apply integral_congr_ae
    filter_upwards [(smoothGraph_ae φ hφ hc hs).1] with z hz
    change mass Ω v z=_ at hz
    rw [hz];change mass Ω u z*φ z=φ z*mass Ω u z;ring
  have hg : (∫ z,⟪grad Ω v z,grad Ω u z⟫_ℝ)=
      ∫ z,∑ i : Fin 2,(endoGradComponent i (grad Ω u)) z*fderiv ℝ φ z (axis i) := by
    apply integral_congr_ae
    have he : ∀ᵐ z ∂(volume:Measure Point),∀ i : Fin 2,(endoGradComponent i (grad Ω u)) z=(grad Ω u z) i := by
      rw [ae_all_iff]; intro i; exact (EuclideanSpace.proj (𝕜:=ℝ) i).coeFn_compLpL _
    filter_upwards [(smoothGraph_ae φ hφ hc hs).2,he] with z hz he
    change grad Ω v z=_ at hz
    rw [hz,PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [he i]
    fin_cases i <;> rfl
  rw [hm,hg] at H
  have h1 (i:Fin 2):Integrable (fun z=>(endoGradComponent i (grad Ω u)) z*fderiv ℝ φ z (axis i)) := by
    exact (Lp.memLp (endoGradComponent i (grad Ω u))).integrable_mul (q:=2)
      ((contDiff_partial hφ i).continuous.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ (axis i)))
  have h2 (i:Fin 2):Integrable (fun z=>mass Ω u z*fderiv ℝ (fun w=>fderiv ℝ φ w (axis i)) z (axis i)) := by
    exact (Lp.memLp (mass Ω u)).integrable_mul (q:=2) ((contDiff_partial (contDiff_partial hφ i) i).continuous.memLp_of_hasCompactSupport ((hc.fderiv_apply ℝ (axis i)).fderiv_apply ℝ (axis i)))
  have h3:Integrable (fun z=>mass Ω u z*φ z) := (Lp.memLp (mass Ω u)).integrable_mul (q:=2) (hφ.continuous.memLp_of_hasCompactSupport hc)
  rw [integral_finset_sum _ (fun i _=>h1 i)] at H
  have hW (i:Fin 2):=(weakJet_integral Ω u (fun z=>fderiv ℝ φ z (axis i)) (contDiff_partial hφ i) (hc.fderiv_apply ℝ (axis i)) i)
  have h0 : (∑ i :Fin 2,(∫ z,mass Ω u z*fderiv ℝ (fun w=>fderiv ℝ φ w (axis i)) z (axis i)))+
      (∑ i :Fin 2,(∫ z,(endoGradComponent i (grad Ω u)) z*fderiv ℝ φ z (axis i)))=0 := by
    rw [←Finset.sum_add_distrib];simp_rw [hW,Finset.sum_const_zero]
  have hφm:(∫ z,φ z*mass Ω u z)=∫ z,mass Ω u z*φ z := by congr 1;funext z;ring
  rw [hφm] at H
  simp only [planarLaplacian,mul_add,Finset.mul_sum] 
  have hh:Integrable (fun z=>∑ i:Fin 2,mass Ω u z*fderiv ℝ (fun w=>fderiv ℝ φ w (axis i)) z (axis i)) :=
    integrable_finset_sum _ (fun i _=>h2 i)
  have hj:Integrable (fun z=>mass Ω u z*(firstLambda Ω*φ z)) := by
    convert h3.const_mul (firstLambda Ω) using 1 <;> funext z <;> ring
  rw [integral_add hh hj,integral_finset_sum _ (fun i _=>h2 i)]
  have hc':(∫ z,mass Ω u z*(firstLambda Ω*φ z))=firstLambda Ω*∫ z,mass Ω u z*φ z := by
    rw [←integral_const_mul];congr 1;funext z;ring
  rw [hc']
  linarith

#print axioms nonnegative_ground
#print axioms weakGround_exists
#print axioms weakGround_distribution
end SemidiskPhysical
