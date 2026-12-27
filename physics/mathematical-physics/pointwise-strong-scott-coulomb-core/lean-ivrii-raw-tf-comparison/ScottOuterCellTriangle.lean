import ScottTFOuterDensity
import ScottPhysicalCellVolume

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology
local notation "X" => Space 3
set_option maxHeartbeats 700000

/-- Combine actual rescaled density-to-TF integral with the
uniform center approximation on the same B4 cell. -/
theorem outer_cell_triangle (f g:X→ℝ)(h:ℝ)(A E:ℝ)
    (hf:Measurable f)(hg:Measurable g)
    (hI:IntegrableOn (fun x=>|f x-g x|) (ball (0:X) 4))
    (hA:(∫ x in ball (0:X) 4,|f x-g x|)≤A)
    (hE:∀ x∈ball (0:X) 4,|g x-h|≤E):
    IntegrableOn (fun x=>|f x-h|) (ball (0:X) 4) ∧
    (∫ x in ball (0:X) 4,|f x-h|)≤A+E*tagFourVolume:=by
  have hMeas:Measurable (fun x=>|g x-h|):=continuous_abs.measurable.comp (hg.sub_const h)
  have hMass:=hydrogen_cell_mass_budget (fun x=>|g x-h|) hMeas (fun x hx=>⟨abs_nonneg _,hE x hx⟩)
  have hMeasFh:Measurable (fun x=>|f x-h|):=continuous_abs.measurable.comp (hf.sub_const h)
  have hDom:∀ x,|f x-h|≤|f x-g x|+|g x-h|:=by
    intro x
    conv_lhs=>rw [show f x-h=(f x-g x)+(g x-h) by ring]
    exact abs_add_le _ _
  have hInt:IntegrableOn (fun x=>|f x-h|) (ball (0:X) 4):=
    (hI.add hMass.1).mono' hMeasFh.aestronglyMeasurable
      (ae_of_all _ (fun x=>by rw [Real.norm_of_nonneg (abs_nonneg _)];exact hDom x))
  refine ⟨hInt,?_⟩
  have hIntegral:=setIntegral_mono_on hInt (hI.add hMass.1) measurableSet_ball (fun x _=>hDom x)
  change (∫ x in ball (0:X) 4,|f x-h|)≤(∫ x in ball (0:X) 4,|f x-g x|+|g x-h|) at hIntegral
  rw [integral_add hI hMass.1] at hIntegral
  exact hIntegral.trans (add_le_add hA hMass.2)

/-- Explicit coefficient for the derived outer normalized error. -/
def tfOuterWeylLip (B:ℝ):ℝ:=tfWeylCoeff*(2*Real.sqrt (11+2*B))
def ivriiOuterAdapterCoeff (A B H:ℝ):ℝ:=
  64*A+tagFourVolume*(tfOuterWeylLip B*(10+2*B)+2*H)

theorem ivrii_outer_adapter_coeff_pos {A B H:ℝ}(hA:0<A)(hB:0≤B)(hH:0≤H):
    0 < ivriiOuterAdapterCoeff A B H:=by
  unfold ivriiOuterAdapterCoeff tfOuterWeylLip
  have hV:=tag_four_volume_pos
  have hW:=tf_weyl_coeff_pos
  positivity

theorem outer_raw_budget {A B H L V w b₁ b₂ b₃:ℝ}
    (hA:0≤A)(hB:0≤B)(hH:0≤H)(hL:0≤L)(hV:0≤V)
    (hw:0≤w)(hb1:0≤b₁)(hb2:0≤b₂)(hb3:0≤b₃):
    A*(16*w+64*b₁)+(L*(8*b₁+(2+2*B)*b₂)+2*H*b₃)*V≤
      (64*A+V*(L*(10+2*B)+2*H))*(2*w+b₁+b₂+b₃):=by
  have hBsum: 8*b₁+(2+2*B)*b₂≤(10+2*B)*(2*w+b₁+b₂+b₃):=by
    nlinarith only [hw,hb1,hb2,hb3,mul_nonneg hB hb1,mul_nonneg hB hb3,mul_nonneg hB hw]
  have hE:(L*(8*b₁+(2+2*B)*b₂)+2*H*b₃)≤(L*(10+2*B)+2*H)*(2*w+b₁+b₂+b₃):=by
    have I:=mul_le_mul_of_nonneg_left hBsum hL
    have J:=mul_le_mul_of_nonneg_left (show b₃≤2*w+b₁+b₂+b₃ by linarith only [hw,hb1,hb2]) (show 0≤2*H by positivity)
    nlinarith only [I,J]
  have hA':A*(16*w+64*b₁)≤64*A*(2*w+b₁+b₂+b₃):=by
    have I:=mul_le_mul_of_nonneg_left (show 16*w+64*b₁≤64*(2*w+b₁+b₂+b₃) by linarith only [hw,hb2,hb3]) hA
    nlinarith only [I]
  nlinarith only [hA',mul_le_mul_of_nonneg_right hE hV]
end
end ScottKinetic
#print axioms ScottKinetic.outer_cell_triangle
#print axioms ScottKinetic.ivrii_outer_adapter_coeff_pos
#print axioms ScottKinetic.outer_raw_budget
