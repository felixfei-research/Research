import ASEPFiniteRangeCycleTrueSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeSectorBoundedSubmodule {ι:Type*} (N:ι→ℝ) (hN:∀i,0≤N i):Submodule ℝ (ι→ι→ℂ) where
  carrier:={L|∃C:ℝ,0≤C∧∀u v,‖L u v‖≤C*N u*N v}
  zero_mem':=⟨0,le_rfl,by simp⟩
  add_mem':=by
    rintro A B ⟨C,hC,HA⟩ ⟨D,hD,HB⟩
    refine ⟨C+D,add_nonneg hC hD,fun u v=>?_⟩
    change ‖A u v+B u v‖≤(C+D)*N u*N v
    calc
      _≤‖A u v‖+‖B u v‖:=norm_add_le _ _
      _≤C*N u*N v+D*N u*N v:=add_le_add (HA u v) (HB u v)
      _=_:=by ring
  smul_mem':=by
    rintro c A ⟨C,hC,H⟩
    refine ⟨|c| * C,mul_nonneg (abs_nonneg _) hC,fun u v=>?_⟩
    change ‖c • A u v‖≤|c| * C*N u*N v
    rw [norm_smul,Real.norm_eq_abs]
    have H1:=mul_le_mul_of_nonneg_left (H u v) (abs_nonneg c)
    convert H1 using 1 <;> ring

#print axioms asepFiniteRangeSectorBoundedSubmodule
end
end ASEPTwoPin
