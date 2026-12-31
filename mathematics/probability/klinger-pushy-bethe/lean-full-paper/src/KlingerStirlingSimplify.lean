import KlingerStirlingBase

noncomputable section
open Filter Asymptotics
open scoped Topology BigOperators
namespace PushyBethe

def binomialBase (D : ℕ) : ℝ := (D:ℝ)^D/((D:ℝ)-1)^(D-1)
def binomialCoefficient (D : ℕ) : ℝ := Real.sqrt ((D:ℝ)/(2*Real.pi*((D:ℝ)-1)))

theorem stirling_power_ratio (D m : ℕ) (hD : 2≤D) (hm : 0<m) :
    (((D*m:ℕ):ℝ)/Real.exp 1)^(D*m) /
      (((m:ℝ)/Real.exp 1)^m * ((((D-1)*m:ℕ):ℝ)/Real.exp 1)^((D-1)*m))
      = binomialBase D ^ m := by
  have hd : (2:ℝ)≤D := by exact_mod_cast hD
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hh : m≤D*m := by simpa using Nat.mul_le_mul_right m (by omega : 1≤D)
  have he : D*m=m+(D-1)*m := by
    rw [Nat.sub_mul,one_mul]
    omega
  have h1 : (((D*m:ℕ):ℝ)/Real.exp 1)=(D:ℝ)*((m:ℝ)/Real.exp 1) := by push_cast; ring
  have h2 : ((((D-1)*m:ℕ):ℝ)/Real.exp 1)=((D:ℝ)-1)*((m:ℝ)/Real.exp 1) := by
    push_cast [Nat.cast_sub (by omega : 1≤D)]
    ring
  rw [h1,h2,mul_pow,mul_pow]
  set a : ℝ := (m:ℝ)/Real.exp 1
  have ha : a≠0 := by dsimp [a]; positivity
  rw [show a^(D*m)=a^m*a^((D-1)*m) from by rw [←pow_add,he]]
  have hbase : binomialBase D ^ m = (D:ℝ)^(D*m)/((D:ℝ)-1)^((D-1)*m) := by
    unfold binomialBase
    rw [div_pow,←pow_mul,←pow_mul]
  rw [hbase]
  change (D:ℝ)^(D*m)*(a^m*a^((D-1)*m))/(a^m*(((D:ℝ)-1)^((D-1)*m)*a^((D-1)*m)))=_
  field_simp

theorem stirling_sqrt_ratio (D m : ℕ) (hD : 2≤D) (hm : 0<m) :
    Real.sqrt (2*((D*m:ℕ):ℝ)*Real.pi)/
      (Real.sqrt (2*(m:ℝ)*Real.pi)*Real.sqrt (2*(((D-1)*m:ℕ):ℝ)*Real.pi))
       =binomialCoefficient D/Real.sqrt (m:ℝ) := by
  have hd : (2:ℝ)≤D := by exact_mod_cast hD
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hdm : (0:ℝ)<D-1 := by linarith
  have h1 : Real.sqrt (2*((D*m:ℕ):ℝ)*Real.pi)=Real.sqrt (D:ℝ)*Real.sqrt (2*(m:ℝ)*Real.pi) := by
    rw [←Real.sqrt_mul (by positivity : (0:ℝ)≤D)]
    push_cast; ring_nf
  have h2 : Real.sqrt (2*(((D-1)*m:ℕ):ℝ)*Real.pi)=Real.sqrt (2*Real.pi*((D:ℝ)-1))*Real.sqrt (m:ℝ) := by
    rw [←Real.sqrt_mul (by positivity : 0≤2*Real.pi*((D:ℝ)-1))]
    push_cast [Nat.cast_sub (by omega : 1≤D)]
    ring_nf
  rw [h1,h2,binomialCoefficient,Real.sqrt_div (by positivity : (0:ℝ)≤D)]
  field_simp

theorem base_binomial_asymptotic (D : ℕ) (hD : 2≤D) :
    (fun m : ℕ => ((D*m).choose m:ℝ)) ~[atTop]
      (fun m => binomialCoefficient D / Real.sqrt (m:ℝ) * binomialBase D^m) := by
  apply (base_binomial_asymptotic_raw D hD).congr_right
  filter_upwards [eventually_gt_atTop 0] with m hm
  unfold stirlingTerm
  rw [show Real.sqrt (2*((D*m:ℕ):ℝ)*Real.pi)*(((D*m:ℕ):ℝ)/Real.exp 1)^(D*m) /
      ((Real.sqrt (2*(m:ℝ)*Real.pi)*((m:ℝ)/Real.exp 1)^m)*
      (Real.sqrt (2*(((D-1)*m:ℕ):ℝ)*Real.pi)*((((D-1)*m:ℕ):ℝ)/Real.exp 1)^((D-1)*m))) =
      (Real.sqrt (2*((D*m:ℕ):ℝ)*Real.pi)/
      (Real.sqrt (2*(m:ℝ)*Real.pi)*Real.sqrt (2*(((D-1)*m:ℕ):ℝ)*Real.pi))) *
      ((((D*m:ℕ):ℝ)/Real.exp 1)^(D*m) /
      (((m:ℝ)/Real.exp 1)^m * ((((D-1)*m:ℕ):ℝ)/Real.exp 1)^((D-1)*m))) from by ring]
  rw [stirling_sqrt_ratio D m hD hm,stirling_power_ratio D m hD hm]

#print axioms base_binomial_asymptotic
end PushyBethe
