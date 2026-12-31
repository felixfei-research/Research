import SemidiskWeakInjective
import SteklovPlanarMollifier
import EndoCompactTopEigen
noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem bounded_rect {Ω : Set Point} (hb:Bornology.IsBounded Ω) :
    ∃ x y a b : ℝ,0<a ∧ 0<b ∧ Ω⊆openRect x y a b := by
  obtain ⟨r,hr⟩:=hb.subset_closedBall (0:Point)
  let R:=|r|+1
  have hR:0<R:=by dsimp [R]; positivity
  refine ⟨-R,-R,2*R,2*R,by positivity,by positivity,?_⟩
  intro z hz
  have h:=hr hz
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def] at h
  have hx : |z.1|≤r := by simpa using (le_max_left ‖z.1‖ ‖z.2‖).trans h
  have hy : |z.2|≤r := by simpa using (le_max_right ‖z.1‖ ‖z.2‖).trans h
  have hrR:r<R:=by dsimp [R]; linarith [le_abs_self r]
  have hX:=abs_le.mp hx
  have hY:=abs_le.mp hy
  exact ⟨⟨by linarith [hX.1],by linarith [hX.2]⟩,⟨by linarith [hY.1],by linarith [hY.2]⟩⟩

def smoothGraph {Ω : Set Point} (f : Point→ℝ) (hf:ContDiff ℝ ∞ f)
    (hc:HasCompactSupport f) (hs:tsupport f⊆Ω) : H10 Ω :=
  ⟨WithLp.toLp 2 (endoGlobalSmoothJet f hf hc),
   Submodule.le_topologicalClosure _ (Submodule.subset_span (endo_global_smooth_jet_core f hf hc hs))⟩

theorem smoothGraph_ae {Ω : Set Point} (f : Point→ℝ) (hf:ContDiff ℝ ∞ f)
    (hc:HasCompactSupport f) (hs:tsupport f⊆Ω) :
    (mass Ω (smoothGraph f hf hc hs):Point→ℝ)=ᵐ[(volume:Measure Point)] f ∧
    (grad Ω (smoothGraph f hf hc hs):Point→EuclideanSpace ℝ (Fin 2))=ᵐ[(volume:Measure Point)] actualGradient f :=
  endo_global_smooth_jet_ae f hf hc

theorem mass_pos_norm {Ω : Set Point} (ho:IsOpen Ω) (hn:Ω.Nonempty) : 0<‖mass Ω‖ := by
  obtain ⟨z,hz⟩:=hn
  obtain ⟨r,hr,hs⟩:=Metric.isOpen_iff.mp ho z hz
  let b : ContDiffBump z := ⟨r/4,r/2,by positivity,by linarith⟩
  have hf:ContDiff ℝ ∞ (b:Point→ℝ):=b.contDiff
  have hB:tsupport (b:Point→ℝ)⊆Ω := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by dsimp [b]; linarith)).trans hs
  let u:=smoothGraph (b:Point→ℝ) hf b.hasCompactSupport hB
  by_contra! H
  have hzero : mass Ω u=0 := by
    apply norm_eq_zero.mp
    have hh:=(mass Ω).le_opNorm u
    exact le_antisymm (hh.trans (mul_nonpos_of_nonpos_of_nonneg H (norm_nonneg _))) (norm_nonneg _)
  have he:((b:Point→ℝ)=ᵐ[(volume:Measure Point)] (fun _=>0)) := (smoothGraph_ae _ hf b.hasCompactSupport hB).1.symm.trans (by rw [hzero]; exact Lp.coeFn_zero ℝ 2 _)
  have heq := (Continuous.ae_eq_iff_eq volume hf.continuous continuous_const).mp he
  have h1:b z=1:=b.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [b]; positivity))
  have h2:=congrFun heq z
  linarith

theorem mass_compact {Ω : Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) :
    EndoSequentialCompactLinear (mass Ω) := by
  obtain ⟨x,y,a,b,ha,hb,hs⟩:=bounded_rect hb
  exact enclosed_mass_compact ho.measurableSet ha hb hs

theorem mass_norm_le_one (Ω : Set Point) : ‖mass Ω‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  have H:=graph_norm Ω u
  nlinarith [norm_nonneg u,norm_nonneg (mass Ω u),sq_nonneg ‖grad Ω u‖]

theorem graph_inner (Ω : Set Point) (u v : H10 Ω) :
    ⟪u,v⟫_ℝ=⟪mass Ω u,mass Ω v⟫_ℝ+⟪grad Ω u,grad Ω v⟫_ℝ := rfl

def firstLambda (Ω : Set Point) : ℝ := (‖mass Ω‖^2)⁻¹-1

theorem ground_exists_weak {Ω : Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty) :
    ∃ u : H10 Ω,‖mass Ω u‖=1 ∧ ‖grad Ω u‖^2=firstLambda Ω ∧
      ∀ v : H10 Ω,⟪grad Ω v,grad Ω u⟫_ℝ=firstLambda Ω*⟪mass Ω v,mass Ω u⟫_ℝ := by
  have hp:=mass_pos_norm ho hn
  obtain ⟨x,hx,hg⟩:=endo_compact_top_eigen (mass Ω) hp (mass_compact ho hb)
  have hm:=endo_gram_eigen_mass (mass Ω) hg
  rw [hx,one_pow,mul_one] at hm
  have hmx:‖mass Ω x‖=‖mass Ω‖:=(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hm
  let u: H10 Ω := ‖mass Ω‖⁻¹ • x
  have hu:‖mass Ω u‖=1 := by
    dsimp [u]
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),hmx,inv_mul_cancel₀ hp.ne']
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
  refine ⟨u,hu,?_,heu⟩
  have H:=heu u
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hu,one_pow,mul_one] at H
  exact H

theorem first_rayleigh {Ω : Set Point} (ho:IsOpen Ω) (hn:Ω.Nonempty) (u:H10 Ω) :
    firstLambda Ω*‖mass Ω u‖^2≤‖grad Ω u‖^2 := by
  have hp:=mass_pos_norm ho hn
  have H:=pow_le_pow_left₀ (norm_nonneg _) ((mass Ω).le_opNorm u) 2
  rw [mul_pow,graph_norm] at H
  unfold firstLambda
  have hq:0<‖mass Ω‖^2:=sq_pos_of_pos hp
  apply (mul_le_mul_right hq).mp
  field_simp [hq.ne']
  nlinarith only [H]

#print axioms bounded_rect
#print axioms smoothGraph_ae
#print axioms mass_pos_norm
#print axioms mass_compact
#print axioms ground_exists_weak
#print axioms first_rayleigh
end SemidiskPhysical
