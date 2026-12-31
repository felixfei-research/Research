import OseenActualL2Operations
open MeasureTheory Filter Set BigOperators
noncomputable section
namespace OseenStability

def L2Converges (f:ℕ→V→ℝ) (u:V→ℝ):Prop :=
    ∃ (hf:∀ n,L2mem (f n)) (hu:L2mem u),
      Tendsto (fun n=>asL2 (f n) (hf n)) atTop (nhds (asL2 u hu))

theorem L2Converges.add {f g:ℕ→V→ℝ} {u w:V→ℝ}
    (hf:L2Converges f u) (hg:L2Converges g w) :
    L2Converges (fun n x=>f n x+g n x) (fun x=>u x+w x) := by
  obtain ⟨hf,hu,hF⟩:=hf
  obtain ⟨hg,hw,hG⟩:=hg
  refine ⟨fun n=>(hf n).add (hg n),hu.add hw,?_⟩
  have he(n:ℕ):asL2 (fun x=>f n x+g n x) ((hf n).add (hg n))=asL2 (f n) (hf n)+asL2 (g n) (hg n):=asL2_add _ _ _ _
  simp_rw [he,asL2_add u w hu hw]
  exact hF.add hG

theorem L2Converges.sub {f g:ℕ→V→ℝ} {u w:V→ℝ}
    (hf:L2Converges f u) (hg:L2Converges g w) :
    L2Converges (fun n x=>f n x-g n x) (fun x=>u x-w x) := by
  obtain ⟨hf,hu,hF⟩:=hf
  obtain ⟨hg,hw,hG⟩:=hg
  refine ⟨fun n=>(hf n).sub (hg n),hu.sub hw,?_⟩
  have he(n:ℕ):asL2 (fun x=>f n x-g n x) ((hf n).sub (hg n))=asL2 (f n) (hf n)-asL2 (g n) (hg n):=asL2_sub _ _ _ _
  simp_rw [he,asL2_sub u w hu hw]
  exact hF.sub hG

theorem L2Converges.mul_bounded {f:ℕ→V→ℝ} {u:V→ℝ} (hf:L2Converges f u)
    (g:V→ℝ) (hg:AEStronglyMeasurable g volume) (C:ℝ) (hC:0≤C)
    (hb:∀ᵐ x ∂volume,‖g x‖≤C):
    L2Converges (fun n x=>g x*f n x) (fun x=>g x*u x) := by
  obtain ⟨hf,hu,hF⟩:=hf
  exact ⟨fun n=>l2_mul_bounded (f n) g (hf n) hg C hC hb,l2_mul_bounded u g hu hg C hC hb,
    l2_mul_tendsto hf hu hF g hg C hC hb⟩

theorem L2Converges.radial_mul {f:ℕ→V→ℝ} {u:V→ℝ} (hf:L2Converges f u) (i:Fin 3) :
    L2Converges (fun n x=>radial x i*f n x) (fun x=>radial x i*u x) :=
  hf.mul_bounded _ (radial_component_measurable i) 1 (by norm_num)
    (Eventually.of_forall (fun x=>radial_component_bound x i))

theorem L2Converges.const {u:V→ℝ} (hu:L2mem u):L2Converges (fun _=>u) u :=
  ⟨fun _=>hu,hu,tendsto_const_nhds⟩

theorem L2Converges.congr {f g:ℕ→V→ℝ} {u w:V→ℝ} (hf:L2Converges f u)
    (hfg:∀ n,f n=ᵐ[volume]g n) (huw:u=ᵐ[volume]w) :
    L2Converges g w := by
  obtain ⟨hf,hu,ht⟩:=hf
  let hg(n:ℕ):L2mem (g n):=(hf n).ae_eq (hfg n)
  let hw:L2mem w:=hu.ae_eq huw
  refine ⟨hg,hw,?_⟩
  have h1(n:ℕ):asL2 (f n) (hf n)=asL2 (g n) (hg n):=l2_congr_ae _ _ _ _ (hfg n)
  have h2:asL2 u hu=asL2 w hw:=l2_congr_ae _ _ _ _ huw
  simpa only [h1,h2] using ht

theorem L2Converges.sq_integral {f:ℕ→V→ℝ} {u:V→ℝ} (h:L2Converges f u) :
    Tendsto (fun n=>∫ x,(f n x)^2) atTop (nhds (∫ x,(u x)^2)) := by
  obtain ⟨hf,hu,ht⟩:=h
  simp_rw [←l2_sq_integral _ (hf _),←l2_sq_integral _ hu]
  exact (continuous_norm.continuousAt.tendsto.comp ht).pow 2

theorem l2_product_integral (f g:V→ℝ) (hf:L2mem f) (hg:L2mem g):
    @inner ℝ L2 _ (asL2 f hf) (asL2 g hg) = ∫ x,f x*g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x h1 h2
  change (asL2 g hg x)*(asL2 f hf x)=_
  rw [show asL2 f hf x=f x from h1,show asL2 g hg x=g x from h2]
  ring

theorem L2Converges.product_integral {f g:ℕ→V→ℝ} {u w:V→ℝ}
    (hf:L2Converges f u) (hg:L2Converges g w):
    Tendsto (fun n=>∫ x,f n x*g n x) atTop (nhds (∫ x,u x*w x)) := by
  obtain ⟨hf,hu,hF⟩:=hf
  obtain ⟨hg,hw,hG⟩:=hg
  simp_rw [←l2_product_integral _ _ (hf _) (hg _),←l2_product_integral _ _ hu hw]
  exact hF.inner hG

#print axioms L2Converges.mul_bounded
#print axioms L2Converges.sq_integral
#print axioms L2Converges.product_integral
end OseenStability
