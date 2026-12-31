import SteklovOneDimensionalParseval
import EndoDiagonalEnergy
noncomputable section
open Set Filter MeasureTheory
open scoped Interval Topology
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 2000000
theorem steklov_axis_sin_deriv_coeff {a : ℝ} (ha : 0<a)
    (f g : ℝ→ℝ) (hf : Continuous f) (hg : Continuous g) (hD : ∀ x,HasDerivAt f (g x) x) (n : ℕ) :
    steklovAxisCoeff a true g n= -endoFrequency a (Int.ofNat (n+1))*steklovAxisCoeff a false f (n+1) := by
  let q:=endoFrequency a (Int.ofNat (n+1))
  have HD (x : ℝ) : HasDerivAt (fun x=>endoSin a n x*f x)
      (q*endoCos a (n+1) x*f x+endoSin a n x*g x) x := by
    convert (endo_sin_derivative a n x).mul (hD x) using 1 <;> ring
  have hC : Continuous (fun x=>q*endoCos a (n+1) x*f x+endoSin a n x*g x) :=
    ((continuous_const.mul (endo_trig_cont a false (n+1))).mul hf).add
      ((endo_trig_cont a true n).mul hg)
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>HD x) (hC.intervalIntegrable 0 a)
  rw [endo_sin_edge_end ha,endo_sin_edge_zero,zero_mul,zero_mul,sub_zero] at H
  change (∫ y in 0..a,q*endoTrig a false (n+1) y*f y+endoTrig a true n y*g y)=0 at H
  rw [intervalIntegral.integral_add (((continuous_const.mul (endo_trig_cont a false (n+1))).mul hf).intervalIntegrable _ _)
      (((endo_trig_cont a true n).mul hg).intervalIntegrable _ _)] at H
  have HE : (fun x=>q*endoCos a (n+1) x*f x)=fun x=>q*(endoCos a (n+1) x*f x) := by funext x;ring
  change (∫ y in 0..a,q*endoCos a (n+1) y*f y)+(∫ y in 0..a,endoSin a n y*g y)=0 at H
  rw [HE,intervalIntegral.integral_const_mul] at H
  unfold steklovAxisCoeff
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ha.le,←intervalIntegral.integral_of_le ha.le]
  change (∫ x in 0..a,endoSin a n x*g x)= -q*(∫ x in 0..a,endoCos a (n+1) x*f x)
  linarith
theorem steklov_axis_dx_parseval {a : ℝ} (ha : 0<a)
    (f g : ℝ→ℝ) (hf : Continuous f) (hg : Continuous g) (hD : ∀ x,HasDerivAt f (g x) x) :
    Summable (fun n=> (endoModeFreq a false n*steklovAxisCoeff a false f n)^2) ∧
      (∑' n,(endoModeFreq a false n*steklovAxisCoeff a false f n)^2)=∫ x in Icc (0:ℝ) a,(g x)^2 := by
  let A (n : ℕ):=(endoModeFreq a false n*steklovAxisCoeff a false f n)^2
  let B (n : ℕ):=(steklovAxisCoeff a true g n)^2
  obtain ⟨hB,HB⟩:=steklov_axis_parseval ha true hg
  have h0 : A 0=0 := by simp [A,endoModeFreq,endoTrigIndex,endoFrequency]
  have HE (n : ℕ) : A (n+1)=B n := by
    unfold A B
    rw [steklov_axis_sin_deriv_coeff ha f g hf hg hD,neg_mul,neg_sq]
    rfl
  have hA' : Summable (fun n=>A (n+1)):=hB.congr (fun n=>(HE n).symm)
  have hA : Summable A:=(summable_nat_add_iff 1).mp hA'
  refine ⟨hA,?_⟩
  change ∑' n,A n=_
  rw [←hA.sum_add_tsum_nat_add 1]
  simp only [Finset.range_one,Finset.sum_singleton,h0,zero_add,HE]
  exact HB
#print axioms steklov_axis_sin_deriv_coeff
#print axioms steklov_axis_dx_parseval
end SharpSteklov
