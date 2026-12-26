import KleinGordonCubicDifferenceLinearization
import KleinGordonNonlinearDifferenceTail

open Set Filter MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000

noncomputable def physicalCentralComplement : Wiener→L[ℂ] Wiener :=
  wienerDiagonalCLM (fun n=>if n=1 ∨ n= -1 then 0 else 1) 1 zero_le_one
    (fun n=>by dsimp only;split_ifs <;> norm_num)

theorem physicalCentralComplement_apply (v : Wiener) (n : ℤ) :
    physicalCentralComplement v n=(if n=1 ∨ n= -1 then 0 else 1)*v n := rfl

theorem physicalCentralComplement_norm (v : Wiener) : ‖physicalCentralComplement v‖≤‖v‖ := by
  have h := wienerDiagonal_norm_bound (fun n=>if n=1 ∨ n= -1 then 0 else 1) 1 zero_le_one
    (fun n=>by dsimp only;split_ifs <;> norm_num) v
  simpa only [one_mul] using h

theorem physicalCentral_split (v : Wiener) (h : v (-1)= -v 1) :
    v=toWiener (central (v 1))+physicalCentralComplement v := by
  ext n
  change v n=central (v 1) n+physicalCentralComplement v n
  rw [physicalCentralComplement_apply]
  by_cases h1 : n=1
  · subst n; simp [central_apply_one]
  by_cases h2 : n= -1
  · subst n; simp [central_apply_neg_one,h]
  · rw [central_apply_other _ _ h1 h2,if_neg (not_or.mpr ⟨h1,h2⟩),one_mul,zero_add]

theorem physicalCentral_split_norm (v : Wiener) (h : v (-1)= -v 1) :
    ‖v‖≤2*‖v 1‖+‖physicalCentralComplement v‖ := by
  have he := physicalCentral_split v h
  calc
    ‖v‖ = ‖toWiener (central (v 1))+physicalCentralComplement v‖ := congrArg norm he
    _ ≤ ‖toWiener (central (v 1))‖+‖physicalCentralComplement v‖ := norm_add_le _ _
    _ ≤ _ := by rw [toWiener_norm];exact add_le_add_right (fourierL1_central_bound _) _

local infixl:75 " ⋆ " => wienerConvolution

/-- Original physical leading state: because e²=−1, the negative cubic
linearization has central coefficient +6/x². The full noncentral
coupling is retained as an exact remainder. -/
theorem physical_central_linearization (v : Wiener) (e : ℂ) (x : ℝ) (hx : 0<x)
    (he : e^2= -1) (hodd : v (-1)= -v 1) :
    let a := ((e⁻¹*(x:ℂ)⁻¹) • leadWiener)
    (-(a⋆a)⋆v) 1=((6/x^2:ℝ):ℂ)*v 1+
      (-(a⋆a)⋆physicalCentralComplement v) 1 := by
  dsimp only
  let z := e⁻¹*(x:ℂ)⁻¹
  have hz : z*z= -((x:ℂ)^2)⁻¹ := by
    unfold z
    have he0 : e≠0 := by intro h;rw [h] at he;norm_num at he
    have hx0 : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
    field_simp [he0,hx0]
    rw [he];norm_num
  have heq := physicalCentral_split v hodd
  have hlin : ((leadWiener⋆leadWiener)⋆toWiener (central (v 1))) 1=6*v 1 := by
    unfold leadWiener
    rw [wienerConvolution_finite,wienerConvolution_finite,toWiener_apply,←pow_two]
    simpa only [central_apply_one] using leadFourier_sq_central (central (v 1)) (by rw [central_apply_neg_one,central_apply_one])
      (central_apply_other _ _ (by norm_num) (by norm_num))
  change (-((z • leadWiener)⋆(z • leadWiener))⋆v) 1=_
  have hs : (z • leadWiener)⋆(z • leadWiener)=(z*z) • (leadWiener⋆leadWiener) := by
    rw [wienerConvolution_smul_left,wienerConvolution_smul_right,smul_smul]
  -- Work at the linear map applied to the exact split.
  have hh : (-((z • leadWiener)⋆(z • leadWiener))⋆v) 1=
      (-((z • leadWiener)⋆(z • leadWiener))⋆toWiener (central (v 1))) 1+
      (-((z • leadWiener)⋆(z • leadWiener))⋆physicalCentralComplement v) 1 := by
    conv_lhs => rw [heq]
    rw [wienerConvolution_add_right]
    change -(((z • leadWiener)⋆(z • leadWiener)⋆toWiener (central (v 1))) 1+
      ((z • leadWiener)⋆(z • leadWiener)⋆physicalCentralComplement v) 1)=
      -((z • leadWiener)⋆(z • leadWiener)⋆toWiener (central (v 1))) 1+
      -((z • leadWiener)⋆(z • leadWiener)⋆physicalCentralComplement v) 1
    ring
  rw [hh]
  congr 1
  rw [hs,wienerConvolution_smul_left]
  change -((z*z)*((leadWiener⋆leadWiener)⋆toWiener (central (v 1))) 1)=_
  rw [hlin,hz]
  push_cast
  ring

end KGActual
#print axioms KGActual.physicalCentral_split_norm
#print axioms KGActual.physical_central_linearization
