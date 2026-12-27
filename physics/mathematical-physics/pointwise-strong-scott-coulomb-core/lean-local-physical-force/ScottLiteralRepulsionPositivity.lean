import ScottActualCurriedIonicValue
import ScottCurriedRepulsionPotential

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {X H:Type*}[MeasurableSpace X] {μ:Measure X}
    [NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]

/-- Actual L² multiplication pairing, for literal nonnegative scalar
multiplication and no boundedness requirement on the multiplier. -/
theorem actual_literal_multiplier_nonneg (f:X→H)(w:X→ℝ)(hw:∀ x,0≤w x)
    (hf:MemLp f 2 μ)(hg:MemLp (fun x=>w x • f x) 2 μ):
    0≤(⟪hf.toLp f,hg.toLp _⟫_ℂ).re:=by
  rw [L2.inner_def]
  change 0≤Complex.reCLM (∫ x:X,⟪hf.toLp f x,hg.toLp _ x⟫_ℂ ∂μ)
  rw [←Complex.reCLM.integral_comp_comm (L2.integrable_inner (hf.toLp f) (hg.toLp _))]
  apply integral_nonneg_of_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x h1 h2
  change 0≤(⟪hf.toLp f x,hg.toLp _ x⟫_ℂ).re
  rw [h1,h2]
  change 0≤(⟪f x,(w x:ℂ) • f x⟫_ℂ).re
  rw [inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (hw x) (inner_self_nonneg (𝕜:=ℂ))

variable {k n s:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "F" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
local notation "P" => Lp (SpinSpace (n+1) s) 2 (Measure.prod (volume:Measure (Space (k+3))) (volume:Measure (Space 3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)
set_option maxHeartbeats 1200000

theorem remote_repulsion_nonneg (idx:Fin (k+3)≃Fin n×Fin 3)(y:Space (k+3))(x:Space 3):
    0≤remoteRepulsion idx y x:=
  Finset.sum_nonneg (fun i _=>one_div_nonneg.mpr (norm_nonneg _))

theorem actual_repulsion_fiber_nonneg_bridge (idx:Fin (k+3)≃Fin n×Fin 3)(t:Fin s)
    (a:ℝ)(ha:0≤a)(U:P)(g h:Space 3→fermionicSector (s:=s) idx)
    (hg:∀ᵐ x ∂(volume:Measure (Space 3)),∃ hU:MemLp (fun y=>spinTagSelect t (U (y,x))) 2 volume,
      ((g x:fermionicSector (s:=s) idx):F)=hU.toLp _)
    (hh:∀ᵐ x ∂(volume:Measure (Space 3)),
      ∃ hm:MemLp (fun y=>(a*remoteRepulsion idx y x) • spinTagSelect t (U (y,x))) 2 volume,
        ((h x:fermionicSector (s:=s) idx):F)=hm.toLp _):
    ∀ᵐ x ∂(volume:Measure (Space 3)),0≤(⟪g x,h x⟫_ℂ).re:=by
  filter_upwards [hg,hh] with x hg hh
  obtain ⟨hU,hUg⟩:=hg
  obtain ⟨hW,hWh⟩:=hh
  change 0≤(⟪((g x:fermionicSector (s:=s) idx):F),((h x:fermionicSector (s:=s) idx):F)⟫_ℂ).re
  rw [hUg,hWh]
  exact actual_literal_multiplier_nonneg _ _ (fun y=>mul_nonneg ha (remote_repulsion_nonneg idx y x)) hU hW

end
end ScottKinetic
#print axioms ScottKinetic.actual_literal_multiplier_nonneg
#print axioms ScottKinetic.actual_repulsion_fiber_nonneg_bridge
