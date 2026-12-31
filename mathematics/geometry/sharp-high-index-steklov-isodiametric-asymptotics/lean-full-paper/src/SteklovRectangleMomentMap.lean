import SteklovRectanglePenalty
import SteklovRectangleCartesian
import SteklovPhysicalVariational
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 3000000

def steklovRectEndMoment (h d : ℝ) (k : ℕ×ℕ) : steklovSmoothFunctions→ₗ[ℝ]ℝ where
  toFun f:=steklovRectEndCoeff h (steklovRectShift d (f.val ∘ steklovCartesianCLM)) k
  map_add' f g:=by
    unfold steklovRectEndCoeff steklovRectShift
    simp only [Function.comp_apply,Submodule.coe_add,Pi.add_apply,mul_add]
    exact integral_add (endo_rect_cont_integrable ((endo_rectMode_cont _ _ false false k).mul
      (((show ContDiff ℝ 1 f.val from f.property).continuous.comp steklovCartesianCLM.continuous).comp (continuous_id.add continuous_const))))
      (endo_rect_cont_integrable ((endo_rectMode_cont _ _ false false k).mul
      (((show ContDiff ℝ 1 g.val from g.property).continuous.comp steklovCartesianCLM.continuous).comp (continuous_id.add continuous_const))))
  map_smul' c f:=by
    unfold steklovRectEndCoeff steklovRectShift
    simp only [Function.comp_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [show (fun z : ℝ×ℝ=>endoRectMode (2*h) (2*h) false false k z*(c*f.val (steklovCartesianCLM (z+(d,0)))))=
      (fun z=>c*(endoRectMode (2*h) (2*h) false false k z*f.val (steklovCartesianCLM (z+(d,0))))) by funext z;ring,integral_const_mul]

def steklovRectAxisMoment (a d y : ℝ) (n : ℕ) : steklovSmoothFunctions→ₗ[ℝ]ℝ where
  toFun f:=steklovRectCoeff a (steklovRectShift d (f.val ∘ steklovCartesianCLM)) n y
  map_add' f g:=by
    unfold steklovRectCoeff steklovAxisCoeff steklovRectShift
    simp only [Function.comp_apply,Submodule.coe_add,Pi.add_apply,mul_add]
    exact integral_add (((endo_trig_cont a false n).mul
      (((show ContDiff ℝ 1 f.val from f.property).continuous.comp steklovCartesianCLM.continuous).comp
        ((continuous_id.prodMk continuous_const).add continuous_const))).continuousOn.integrableOn_compact isCompact_Icc)
      (((endo_trig_cont a false n).mul
      (((show ContDiff ℝ 1 g.val from g.property).continuous.comp steklovCartesianCLM.continuous).comp
        ((continuous_id.prodMk continuous_const).add continuous_const))).continuousOn.integrableOn_compact isCompact_Icc)
  map_smul' c f:=by
    unfold steklovRectCoeff steklovAxisCoeff steklovRectShift
    simp only [Function.comp_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [show (fun x : ℝ=>endoTrig a false n x*(c*f.val (steklovCartesianCLM ((x,y)+(d,0)))))=
      (fun x=>c*(endoTrig a false n x*f.val (steklovCartesianCLM ((x,y)+(d,0))))) by funext x;ring,integral_const_mul]

abbrev SteklovRectangleMomentIndex (M : ℕ) := Sum (Fin 2 × (Fin 10 × Fin 10)) (Fin M)

def steklovRectMoment (a h : ℝ) (M : ℕ) (i : SteklovRectangleMomentIndex M) :
    steklovSmoothFunctions→ₗ[ℝ]ℝ :=
  match i with
  | .inl j => steklovRectEndMoment h (if j.1=0 then 0 else a-2*h) (j.2.1,j.2.2)
  | .inr j => steklovRectAxisMoment (a-4*h) (2*h) 0 j+steklovRectAxisMoment (a-4*h) (2*h) (2*h) j

theorem steklov_rect_moment_card (M : ℕ) : Fintype.card (SteklovRectangleMomentIndex M)=200+M := by simp

theorem steklov_rect_moment_kernel {d M : ℕ} (hd : 200+M<d) (a h : ℝ)
    (f : Fin d→steklovSmoothFunctions) :
    ∃ c : Fin d→ℝ,c≠0 ∧ ∀ j,steklovRectMoment a h M j (∑ i,c i • f i)=0 := by
  let ι:=SteklovRectangleMomentIndex M
  let e:=Fintype.equivFin ι
  let L:(Fin d→ℝ)→ₗ[ℝ](Fin (Fintype.card ι)→ℝ):=
    { toFun:=fun c j=>∑ i,c i*steklovRectMoment a h M (e.symm j) (f i)
      map_add':=by intro x y;funext j;simp [add_mul,Finset.sum_add_distrib]
      map_smul':=by intro c x;funext j;simp [Finset.mul_sum,mul_assoc] }
  obtain ⟨c,hc,hL⟩:=endo_codim_fin_kernel (show Fintype.card ι<d by simpa [ι,steklov_rect_moment_card] using hd) L
  refine ⟨c,hc,fun j=>?_⟩
  have H:=congrFun hL (e j)
  change (∑ i,c i*steklovRectMoment a h M (e.symm (e j)) (f i))=0 at H
  rw [Equiv.symm_apply_apply] at H
  simpa only [map_sum,map_smul,smul_eq_mul] using H
#print axioms steklov_rect_moment_kernel
end SharpSteklov
