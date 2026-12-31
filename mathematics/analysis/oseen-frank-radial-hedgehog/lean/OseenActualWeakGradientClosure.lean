import OseenActualL2Converges
import OseenActualSmoothTestDensity
open MeasureTheory Set Filter
open scoped ENNReal ContDiff InnerProductSpace
noncomputable section
namespace OseenStability

def weakPartial (f g:V→ℝ) (j:Fin 3) : Prop :=
  ∀ φ:V→ℝ,ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∫ x,f x*pd φ j x)=-(∫ x,g x*φ x)

theorem weakPartial_of_approx (f g:V→ℝ) (j:Fin 3) (a:ℕ→V→ℝ)
    (ha:∀ n,ContDiff ℝ 1 (a n)) (hc:∀ n,HasCompactSupport (a n))
    (hf:L2Converges a f) (hg:L2Converges (fun n=>pd (a n) j) g) :
    weakPartial f g j := by
  intro φ hφ hφc
  have hl:=hf.product_integral (L2Converges.const (mem_l2_cont_compact _ (pd_cont φ hφ j) (pd_support φ hφc j)))
  have hr:=hg.product_integral (L2Converges.const (mem_l2_cont_compact _ hφ.continuous hφc))
  have he: (fun n=>∫ x,a n x*pd φ j x)=fun n=>-(∫ x,pd (a n) j x*φ x) :=
    funext (fun n=>actual_ibp (a n) φ (ha n) hφ (hc n) hφc j)
  rw [he] at hl
  exact tendsto_nhds_unique hl hr.neg

theorem L2_orthogonal_smooth_zero (g:V→ℝ) (hg:L2mem g)
    (h:∀ φ:V→ℝ,ContDiff ℝ 1 φ→HasCompactSupport φ→(∫ x,g x*φ x)=0) :
    g=ᵐ[volume]0 := by
  let G:=asL2 g hg
  have horth : ∀ φ:V→ℝ,∀ hm:L2mem φ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      @inner ℝ L2 _ G (asL2 φ hm)=0 := by
    intro φ hm hs hc
    rw [l2_product_integral]
    exact h φ (hs.of_le (by simp)) hc
  have hG:G=0 := by
    by_contra hne
    have hp:0<‖G‖:=norm_pos_iff.mpr hne
    obtain ⟨φ,hm,hs,hc,happrox⟩:=actual_smooth_L2_dense G (‖G‖/2) (by positivity)
    have ho:=horth φ hm hs hc
    have he:(@inner ℝ L2 _ G (G-asL2 φ hm))=‖G‖^2 := by
      rw [inner_sub_right,ho,sub_zero,real_inner_self_eq_norm_sq]
    have hbound:=real_inner_le_norm G (G-asL2 φ hm)
    rw [he] at hbound
    nlinarith only [hbound,mul_lt_mul_of_pos_left happrox hp,hp]
  filter_upwards [hg.coeFn_toLp,Lp.coeFn_zero ℝ 2 (volume:Measure V)] with x hx hz
  have hx':G x=g x:=hx
  rw [hG] at hx'
  exact hx'.symm.trans hz

theorem weakPartial_unique (f g k:V→ℝ) (j:Fin 3) (hg:L2mem g) (hk:L2mem k)
    (h1:weakPartial f g j) (h2:weakPartial f k j) :
    g=ᵐ[volume]k := by
  have hzero : (fun x=>g x-k x)=ᵐ[volume]0 := by
    apply L2_orthogonal_smooth_zero _ (hg.sub hk)
    intro φ hφ hφc
    have hφm:=mem_l2_cont_compact φ hφ.continuous hφc
    have hi : Integrable (fun x=>g x*φ x) := hg.integrable_mul hφm
    have hj : Integrable (fun x=>k x*φ x) := hk.integrable_mul hφm
    have h1':=h1 φ hφ hφc
    have h2':=h2 φ hφ hφc
    change (∫ x,(g x-k x)*φ x)=0
    simp_rw [sub_mul]
    rw [integral_sub hi hj]
    linarith
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

#print axioms weakPartial_of_approx
#print axioms weakPartial_unique
end OseenStability
