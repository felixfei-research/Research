import EndoModeSumShift
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 2000000

def steklovAxisCoeff (a : ℝ) (s : Bool) (f : ℝ→ℝ) (n : ℕ) : ℝ :=
  ∫ x in Icc (0:ℝ) a,endoTrig a s n x*f x

theorem steklov_cos_unit_integral (j : ℕ) :
    (∫ y in Icc (0:ℝ) 1,endoTrig 1 false j y)=if j=0 then 1 else 0 := by
  have H:=endo_trig_inner (by norm_num : (0:ℝ)<1) false j 0
  have h0 (y : ℝ) : endoTrig 1 false 0 y=1 := by simp [endoTrig,endoCos,endoCosNorm,endoFrequency]
  simpa only [h0,mul_one] using H

theorem steklov_axis_mode_pair {a : ℝ} (s : Bool) {f : ℝ→ℝ} (hf : Continuous f) (k : ℕ×ℕ) :
    ⟪endoModeLp a 1 s false k,(endo_rect_cont_memLp (a:=a) (b:=1) (hf.comp continuous_fst)).toLp (f ∘ Prod.fst)⟫_ℝ =
      if k.2=0 then steklovAxisCoeff a s f k.1 else 0 := by
  change endoRectPair (endoRectMode a 1 s false k) (endo_rectMode_cont _ _ _ _ _) _=_
  rw [endo_rect_pair_actual]
  unfold endoRectVolume
  have E : (fun z : ℝ×ℝ=>endoRectMode a 1 s false k z*(f ∘ Prod.fst) z)=
     fun z=> (endoTrig a s k.1 z.1*f z.1)*endoTrig 1 false k.2 z.2 := by
    funext z;unfold endoRectMode; simp only [Function.comp_apply];ring
  rw [E,integral_prod_mul (fun x=>endoTrig a s k.1 x*f x) (fun y=>endoTrig 1 false k.2 y),steklov_cos_unit_integral]
  split <;> simp [steklovAxisCoeff]

theorem steklov_axis_parseval {a : ℝ} (ha : 0<a) (s : Bool)
    {f : ℝ→ℝ} (hf : Continuous f) :
    Summable (fun n=>steklovAxisCoeff a s f n ^2) ∧
      (∑' n,steklovAxisCoeff a s f n ^2)=∫ x in Icc (0:ℝ) a,(f x)^2 := by
  let u:=(endo_rect_cont_memLp (a:=a) (b:=1) (hf.comp continuous_fst)).toLp (f ∘ Prod.fst)
  have hS:=endo_mode_coeff_summable ha (by norm_num : (0:ℝ)<1) s false u
  have H:=endo_mode_parseval ha (by norm_num : (0:ℝ)<1) s false u
  have hNorm : ‖u‖^2=∫ x in Icc (0:ℝ) a,(f x)^2 := by
    rw [endo_memLp_norm_sq]
    unfold endoRectVolume
    have E : (fun z : ℝ×ℝ=>(f ∘ Prod.fst) z^2)=fun z=>(f z.1)^2*(1:ℝ) := by funext z;simp
    rw [E,integral_prod_mul (fun x=>f x^2) (fun _ : ℝ => (1:ℝ))]
    simp
  have HE (k : ℕ×ℕ) : ⟪endoModeLp a 1 s false k,u⟫_ℝ^2=
      if k.2=0 then steklovAxisCoeff a s f k.1 ^2 else 0 := by
    rw [show ⟪endoModeLp a 1 s false k,u⟫_ℝ=if k.2=0 then steklovAxisCoeff a s f k.1 else 0 from steklov_axis_mode_pair s hf k]
    split <;> simp
  simp_rw [HE] at hS H
  rw [hNorm,hS.tsum_prod] at H
  have HS : Summable (fun n=>steklovAxisCoeff a s f n^2) := by
    have h:=hS.comp_injective (i:=fun n : ℕ=>(n,(0:ℕ))) (fun a b h=>congrArg (Prod.fst : ℕ×ℕ→ℕ) h)
    simpa using h
  refine ⟨HS,?_⟩
  have he (n : ℕ) : (∑' j : ℕ,if j=0 then steklovAxisCoeff a s f n^2 else 0)=steklovAxisCoeff a s f n^2 :=
    tsum_eq_single 0 (fun j hj=>if_neg hj)
  simpa only [he] using H
#print axioms steklov_axis_parseval
end SharpSteklov
