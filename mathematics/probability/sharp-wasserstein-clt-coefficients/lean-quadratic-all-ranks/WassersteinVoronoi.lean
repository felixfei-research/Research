import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.Quotient
import Mathlib.Tactic
open Set Metric Topology MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace Pointwise
namespace WQuad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def voronoi (Λ : AddSubgroup E) : Set E := {x | ∀ l : Λ,‖x‖≤‖x-(l:E)‖}

lemma mem_voronoi_iff_inner (Λ : AddSubgroup E) (x : E) :
    x∈voronoi Λ↔∀ l : Λ,2*inner ℝ x (l:E)≤‖(l:E)‖^2 := by
  constructor
  · intro h l
    have he := pow_le_pow_left₀ (norm_nonneg _) (h l) 2
    rw [norm_sub_sq_real] at he
    linarith
  · intro h l
    have he : ‖x‖^2≤‖x-(l:E)‖^2 := by rw [norm_sub_sq_real]; linarith [h l]
    exact le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ)≠0) (norm_nonneg _) he

lemma voronoi_closed (Λ : AddSubgroup E) : IsClosed (voronoi Λ) := by
  have he : voronoi Λ=⋂ l : Λ,{x : E | ‖x‖≤‖x-(l:E)‖} := by
    ext x; simp [voronoi]
  rw [he]
  exact isClosed_iInter (fun _=>isClosed_le continuous_norm (continuous_norm.comp (continuous_id.sub continuous_const)))

lemma voronoi_convex (Λ : AddSubgroup E) : Convex ℝ (voronoi Λ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_voronoi_iff_inner] at hx hy ⊢
  intro l
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  have hx' := mul_le_mul_of_nonneg_left (hx l) ha
  have hy' := mul_le_mul_of_nonneg_left (hy l) hb
  nlinarith only [hx',hy',congrArg (fun c : ℝ=>c*‖(l:E)‖^2) hab]

lemma voronoi_neg_iff (Λ : AddSubgroup E) (x : E) :
    -x∈voronoi Λ↔x∈voronoi Λ := by
  have h (y : E) (hy : y∈voronoi Λ) : -y∈voronoi Λ := by
    intro l
    have hh := hy (-l)
    change ‖y‖≤‖y-((-l:Λ):E)‖ at hh
    change ‖-y‖≤‖-y-(l:E)‖
    rw [norm_neg,show -y-(l:E)=-(y-((-l:Λ):E)) by rw [AddSubgroup.coe_neg]; abel,norm_neg]
    exact hh
  constructor
  · intro hx
    simpa only [neg_neg] using h (-x) hx
  · exact h x

lemma ties_on_frontier (Λ : AddSubgroup E) {x : E} (hx : x∈voronoi Λ)
    {l : Λ} (hl : (l:E)≠0) (htie : ‖x‖=‖x-(l:E)‖) :
    x∈frontier (voronoi Λ) := by
  rw [frontier,(voronoi_closed Λ).closure_eq]
  refine ⟨hx,?_⟩
  intro hi
  have hn := isOpen_interior.mem_nhds hi
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hn
  let s : ℝ := r/(2*‖(l:E)‖)
  have hs : 0<s := div_pos hr (by positivity : 0<2*‖(l:E)‖)
  have hdist : dist (x+s•(l:E)) x=r/2 := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    dsimp [s]
    field_simp [norm_ne_zero_iff.mpr hl]
  have hy : x+s•(l:E)∈voronoi Λ :=
    interior_subset (hball (by rw [mem_ball,hdist]; linarith))
  have heq : 2*inner ℝ x (l:E)=‖(l:E)‖^2 := by
    have he : ‖x‖^2=‖x-(l:E)‖^2 := congrArg (fun u : ℝ=>u^2) htie
    rw [norm_sub_sq_real] at he
    linarith
  have hh := (mem_voronoi_iff_inner Λ _).mp hy l
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at hh
  nlinarith only [heq,hh,mul_pos hs (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hl))]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

lemma voronoi_ae_cover (Λ : AddSubgroup E) (hΛ : IsClosed (Λ:Set E)) (μ : Measure E) :
    ∀ᵐ x ∂μ,∃ l : Λ.op,l+ᵥ x∈voronoi Λ := by
  apply ae_of_all
  intro x
  obtain ⟨l,hl,he⟩ := hΛ.exists_infDist_eq_dist ⟨0,Λ.zero_mem⟩ x
  refine ⟨⟨AddOpposite.op (-l),show -l∈Λ from Λ.neg_mem hl⟩,?_⟩
  change x+(-l)∈voronoi Λ
  rw [←sub_eq_add_neg]
  intro k
  have hh := infDist_le_dist_of_mem (x:=x) (Λ.add_mem hl k.property : l+(k:E)∈(Λ:Set E))
  rw [he,dist_eq_norm,dist_eq_norm,sub_add_eq_sub_sub] at hh
  exact hh

lemma voronoi_fundamental (Λ : AddSubgroup E) (hΛ : IsClosed (Λ:Set E))
    (μ : Measure E) [μ.IsAddHaarMeasure] : IsAddFundamentalDomain Λ.op (voronoi Λ) μ := by
  refine ⟨(voronoi_closed Λ).measurableSet.nullMeasurableSet,voronoi_ae_cover Λ hΛ μ,?_⟩
  intro a b hab
  let g : E := AddOpposite.unop (a:Eᵃᵒᵖ)
  let k : E := AddOpposite.unop (b:Eᵃᵒᵖ)
  let l : Λ := ⟨k-g,Λ.sub_mem b.property a.property⟩
  have hl : (l:E) ≠ 0 := by
    intro hz
    have hEq : k=g := sub_eq_zero.mp hz
    exact hab (Subtype.ext (AddOpposite.unop_injective hEq.symm))
  have hnull := (voronoi_convex Λ).addHaar_frontier μ
  unfold AEDisjoint Function.onFun
  have hN : μ (g+ᵥfrontier (voronoi Λ))=0 := by rw [measure_vadd μ g]; exact hnull
  refine measure_mono_null ?_ hN
  intro x hx
  rcases hx with ⟨⟨y,hy,hxy⟩,⟨z,hz,hxz⟩⟩
  have hyx : y=x-g := by change y+g=x at hxy; abel_nf at hxy ⊢; rw [←hxy]; abel
  have hzx : z=x-k := by change z+k=x at hxz; abel_nf at hxz ⊢; rw [←hxz]; abel
  have he : y-(l:E)=z := by change y-(k-g)=z; rw [hyx,hzx]; abel
  have he' : z-((-l:Λ):E)=y := by rw [AddSubgroup.coe_neg,sub_neg_eq_add,←he]; abel
  have hD : ‖y‖=‖y-(l:E)‖ := by
    rw [he]
    exact le_antisymm (he ▸ hy l) (he' ▸ hz (-l))
  exact ⟨y,ties_on_frontier Λ hy hl hD,by change g+y=x; rw [hyx]; abel⟩

end WQuad
