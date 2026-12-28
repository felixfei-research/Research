import ASEPActualPlaquetteFiniteGraph
open Finset BigOperators
set_option maxHeartbeats 1500000
namespace ASEPPlaquette
noncomputable section

def localEnergy (n:ℕ) (f:State→ℂ) : ℝ := ∑ B∈sector n,∑ i:Fin 4,‖f (lswap i B)-f B‖^2

theorem localEnergy_nonneg (n:ℕ) (f:State→ℂ) : 0≤localEnergy n f := Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _

theorem one_bubble_energy (n:ℕ) (f:State→ℂ) (B:State) (hB:B.card=n) :
    ‖f (bubble B)-f B‖^2≤localEnergy n f := by
  rcases bubble_step B with h|⟨i,h⟩
  · rw [h,sub_self,norm_zero,zero_pow (by decide)]; exact localEnergy_nonneg _ _
  · rw [h]
    unfold localEnergy
    apply le_trans _ (Finset.single_le_sum (f:=fun C:State=>∑ j:Fin 4,‖f (lswap j C)-f C‖^2) (fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _) (show B∈sector n by simp [sector,hB]))
    exact Finset.single_le_sum (f:=fun j:Fin 4=>‖f (lswap j B)-f B‖^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)

theorem localPoincarePoint (n:ℕ) (f:State→ℂ) (B:State) (hB:B.card=n) :
    ‖f B-f (canonical n)‖^2≤36*localEnergy n f := by
  have htel:=Finset.sum_range_sub (fun k:ℕ=>f (bubbleIter k B)) 6
  have heq : (∑ k∈Finset.range 6,(f (bubble (bubbleIter k B))-f (bubbleIter k B)))=f (canonical n)-f B:=by
    rw [bubble_sorted B,hB] at htel
    change (∑ k∈Finset.range 6,(f (bubble (bubbleIter k B))-f (bubbleIter k B)))=f (canonical n)-f B at htel
    exact htel
  rw [norm_sub_rev,←heq]
  have hh:=norm_sum_le (Finset.range 6) (fun k=>f (bubble (bubbleIter k B))-f (bubbleIter k B))
  have hc:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.range 6) (fun _=>(1:ℝ)) (fun k=>‖f (bubble (bubbleIter k B))-f (bubbleIter k B)‖)
  norm_num at hc
  apply ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _=>norm_nonneg _)).mpr hh).trans
  apply hc.trans
  calc
    _ ≤ 6*(∑ k∈Finset.range 6,localEnergy n f) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _=>one_bubble_energy n f (bubbleIter k B) ((bubbleIter_card k B).trans hB))) (by norm_num)
    _ = _ := by simp;ring

theorem localPoincareSqrt (n:ℕ) (f:State→ℂ) (B:State) (hB:B.card=n) :
    ‖f B-f (canonical n)‖≤6*Real.sqrt (localEnergy n f) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (localEnergy_nonneg _ _)]
  norm_num
  exact localPoincarePoint n f B hB

#print axioms localPoincarePoint
#print axioms localPoincareSqrt
end
end ASEPPlaquette
