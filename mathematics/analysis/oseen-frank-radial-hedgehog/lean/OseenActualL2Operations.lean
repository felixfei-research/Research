import OseenActualL2Core
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace OseenStability

theorem asL2_add (f g:V→ℝ) (hf:L2mem f) (hg:L2mem g) :
    asL2 (fun x=>f x+g x) (hf.add hg)=asL2 f hf+asL2 g hg:=MemLp.toLp_add hf hg

theorem asL2_sub (f g:V→ℝ) (hf:L2mem f) (hg:L2mem g) :
    asL2 (fun x=>f x-g x) (hf.sub hg)=asL2 f hf-asL2 g hg:=MemLp.toLp_sub hf hg

theorem l2_mul_tendsto {f:ℕ→V→ℝ} {u:V→ℝ} (hf:∀ n,L2mem (f n)) (hu:L2mem u)
    (h:Tendsto (fun n=>asL2 (f n) (hf n)) atTop (nhds (asL2 u hu)))
    (g:V→ℝ) (hg:AEStronglyMeasurable g volume) (C:ℝ) (hC:0≤C)
    (hb:∀ᵐ x ∂volume,‖g x‖≤C):
    Tendsto (fun n=>asL2 (fun x=>g x*f n x) (l2_mul_bounded (f n) g (hf n) hg C hC hb))
      atTop (nhds (asL2 (fun x=>g x*u x) (l2_mul_bounded u g hu hg C hC hb))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  have hg0:Tendsto (fun n=>C*‖asL2 (f n) (hf n)-asL2 u hu‖) atTop (nhds 0) := by
    simpa using (show Tendsto (fun _ : ℕ=>C) atTop (nhds C) from tendsto_const_nhds).mul h
  refine squeeze_zero (fun n=>norm_nonneg _) ?_ hg0
  intro n
  let A:=l2_mul_bounded (f n) g (hf n) hg C hC hb
  let B:=l2_mul_bounded u g hu hg C hC hb
  rw [←asL2_sub _ _ A B]
  have he: (fun x=>g x*f n x-g x*u x)=(fun x=>g x*(f n x-u x)):=by funext x;ring
  conv_lhs => rw [show asL2 (fun x=>g x*f n x-g x*u x) (A.sub B)=
      asL2 (fun x=>g x*(f n x-u x)) (l2_mul_bounded (fun x=>f n x-u x) g ((hf n).sub hu) hg C hC hb) from
      l2_congr_ae _ _ _ _ (Filter.Eventually.of_forall (fun x=>congrFun he x))]
  rw [←asL2_sub (f n) u (hf n) hu]
  exact l2_mul_bounded_norm _ g ((hf n).sub hu) hg C hC hb

theorem radial_component_bound (x:V) (i:Fin 3) : ‖radial x i‖≤1 := by
  by_cases hx:x=0
  · subst x;simp [radial,radius,r2,dot]
  · have hu:=radial_unit x hx
    unfold dot at hu
    rw [Real.norm_eq_abs]
    have h0:|radial x 0|≤1:=abs_le.mpr ⟨by nlinarith only [hu,sq_nonneg (radial x 1),sq_nonneg (radial x 2)],by nlinarith only [hu,sq_nonneg (radial x 1),sq_nonneg (radial x 2)]⟩
    have h1:|radial x 1|≤1:=abs_le.mpr ⟨by nlinarith only [hu,sq_nonneg (radial x 0),sq_nonneg (radial x 2)],by nlinarith only [hu,sq_nonneg (radial x 0),sq_nonneg (radial x 2)]⟩
    have h2:|radial x 2|≤1:=abs_le.mpr ⟨by nlinarith only [hu,sq_nonneg (radial x 0),sq_nonneg (radial x 1)],by nlinarith only [hu,sq_nonneg (radial x 0),sq_nonneg (radial x 1)]⟩
    fin_cases i <;> assumption
theorem radial_component_measurable (i:Fin 3) : AEStronglyMeasurable (fun x=>radial x i) volume := by
  have hr:Continuous radius:=Real.continuous_sqrt.comp r2_contDiff.continuous
  exact ((continuous_apply i).measurable.div hr.measurable).aestronglyMeasurable

def radialL2mem (g:V→V) (hg:∀ i,L2mem (fun x=>g x i)) : L2mem (fun x=>dot (g x) (radial x)) := by
  have hm(i:Fin 3):L2mem (fun x=>radial x i*g x i) :=
    l2_mul_bounded _ _ (hg i) (radial_component_measurable i) 1 (by norm_num) (Filter.Eventually.of_forall (fun x=>radial_component_bound x i))
  unfold dot
  simpa only [mul_comm] using ((hm 0).add (hm 1)).add (hm 2)

theorem radialL2_tendsto {g:ℕ→V→V} {G:V→V}
    (hg:∀ n i,L2mem (fun x=>g n x i)) (hG:∀ i,L2mem (fun x=>G x i))
    (ht:∀ i,Tendsto (fun n=>asL2 (fun x=>g n x i) (hg n i)) atTop (nhds (asL2 (fun x=>G x i) (hG i)))):
    Tendsto (fun n=>asL2 (fun x=>dot (g n x) (radial x)) (radialL2mem (g n) (hg n))) atTop
      (nhds (asL2 (fun x=>dot (G x) (radial x)) (radialL2mem G hG))) := by
  let hf (n:ℕ) (i:Fin 3) := l2_mul_bounded (fun x=>g n x i) (fun x=>radial x i) (hg n i)
    (radial_component_measurable i) 1 (by norm_num) (Filter.Eventually.of_forall (fun x=>radial_component_bound x i))
  let hF (i:Fin 3) := l2_mul_bounded (fun x=>G x i) (fun x=>radial x i) (hG i)
    (radial_component_measurable i) 1 (by norm_num) (Filter.Eventually.of_forall (fun x=>radial_component_bound x i))
  have H (i:Fin 3): Tendsto (fun n=>asL2 (fun x=>radial x i*g n x i) (hf n i)) atTop
    (nhds (asL2 (fun x=>radial x i*G x i) (hF i))) :=
    l2_mul_tendsto (fun n=>hg n i) (hG i) (ht i) _ (radial_component_measurable i) 1 (by norm_num) (Filter.Eventually.of_forall (fun x=>radial_component_bound x i))
  have hh:=((H 0).add (H 1)).add (H 2)
  have e1(n:ℕ):asL2 (fun x=>dot (g n x) (radial x)) (radialL2mem (g n) (hg n)) =
      asL2 (fun x=>radial x 0*g n x 0) (hf n 0)+asL2 (fun x=>radial x 1*g n x 1) (hf n 1)+
      asL2 (fun x=>radial x 2*g n x 2) (hf n 2) := by
    rw [←asL2_add _ _ (hf n 0) (hf n 1),←asL2_add]
    apply l2_congr_ae
    apply Filter.Eventually.of_forall
    intro x;unfold dot;ring
  have e2:asL2 (fun x=>dot (G x) (radial x)) (radialL2mem G hG) =
      asL2 (fun x=>radial x 0*G x 0) (hF 0)+asL2 (fun x=>radial x 1*G x 1) (hF 1)+
      asL2 (fun x=>radial x 2*G x 2) (hF 2) := by
    rw [←asL2_add _ _ (hF 0) (hF 1),←asL2_add]
    apply l2_congr_ae
    apply Filter.Eventually.of_forall
    intro x;unfold dot;ring
  simp_rw [e1,e2]
  exact hh

#print axioms l2_mul_tendsto
#print axioms radialL2_tendsto
end OseenStability
