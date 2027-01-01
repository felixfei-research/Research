import RobinCorePhysicalWidth
noncomputable section
open Set Filter Real
open scoped Topology NNReal
namespace RobinFull
open SharpSteklov RobinInterval
set_option maxHeartbeats 1100000
theorem real_lip_div_const {X : Type*} [PseudoMetricSpace X] {S:Set X} {f:X→ℝ} {C:ℝ}
    (hC:0≤C) (hf:LipschitzOnWith C.toNNReal f S) {a:ℝ} (ha:0<a) :
    LipschitzOnWith (C/a).toNNReal (fun x=>f x/a) S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have H:=hf.dist_le_mul x hx y hy
  rw [Real.dist_eq,Real.coe_toNNReal _ hC] at H
  rw [Real.dist_eq,Real.coe_toNNReal _ (div_nonneg hC ha.le),←sub_div,abs_div,abs_of_pos ha]
  calc
    _≤(C*dist x y)/a:=div_le_div_of_nonneg_right H ha.le
    _=_:=by ring
theorem core_physical_midline_lip (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) :
    LipschitzOnWith (8*alignedThickness K/alignedLocalizationRadius K β).toNNReal (physicalCoreMidline K)
      (Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)) := by
  let C:=8*alignedThickness K/alignedLocalizationRadius K β
  have hC:0≤C:=div_nonneg (mul_nonneg (by norm_num) (aligned_thickness_spec K).2.1.le) (aligned_localization_radius_pos K hβ).le
  have H:=core_physical_graph_lips K hβ
  have H':LipschitzOnWith (C+C).toNNReal (fun x=>K.roof x+K.floor x) (Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)):=by
    rw [Real.toNNReal_add hC hC];exact H.1.add H.2
  have H'' := real_lip_div_const (add_nonneg hC hC) H' (a:=2) (by norm_num)
  rw [show (C+C)/2=C by ring] at H''
  exact H''
theorem core_physical_width_lip (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) :
    LipschitzOnWith (16/alignedLocalizationRadius K β).toNNReal (physicalCoreWidth K)
      (Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)) := by
  let C:=8*alignedThickness K/alignedLocalizationRadius K β
  have he:= (aligned_thickness_spec K).2.1
  have hr:=aligned_localization_radius_pos K hβ
  have hC:0≤C:=by dsimp [C];positivity
  have H:=core_physical_graph_lips K hβ
  have H':LipschitzOnWith (C+C).toNNReal (fun x=>K.roof x-K.floor x) (Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)):=by
    rw [Real.toNNReal_add hC hC];exact H.1.sub H.2
  have H'' := real_lip_div_const (add_nonneg hC hC) H' he
  have heq : (C+C)/alignedThickness K=16/alignedLocalizationRadius K β:=by dsimp [C];field_simp [he.ne',hr.ne'];norm_num
  rw [heq] at H''
  exact H''
theorem core_physical_frequency_lip (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β)
    (hLarge:8≤(alignedLocalizationRadius K β)^2*alignedThreshold K β) :
    LipschitzOnWith (128*π/(alignedLocalizationRadius K β*alignedThickness K)).toNNReal (physicalCoreFrequency K β)
      (Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)) := by
  have he:= (aligned_thickness_spec K).2.1
  have hr:=aligned_localization_radius_pos K hβ
  have hp : 0<β*alignedThickness K:=mul_pos hβ he
  have H:=(moving_frequency_lipschitz hp).comp (core_physical_width_lip K hβ)
    (fun x hx=>(core_physical_width_bound K hβ hLarge hx).1)
  have H' : LipschitzOnWith (128*π/alignedLocalizationRadius K β).toNNReal (fun x=>movingFrequency (β*alignedThickness K) (physicalCoreWidth K x)) (Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)) := by
    rw [show 128*π/alignedLocalizationRadius K β=(8*π)*(16/alignedLocalizationRadius K β) by ring,
      Real.toNNReal_mul (by positivity : 0≤8*π)]
    exact H
  have H'' := real_lip_div_const (show 0≤128*π/alignedLocalizationRadius K β by positivity) H' he
  rw [div_div] at H''
  exact H''
theorem core_physical_frequency_formula (K : DiameterAlignedBody) (β : ℝ) {x : ℝ} (hx:x∈Ioo (0:ℝ) 1) :
    physicalCoreFrequency K β x=evenRoot (sliceHalfWidth (K.floor x) (K.roof x)*β)/sliceHalfWidth (K.floor x) (K.roof x) := by
  have he:= (aligned_thickness_spec K).2.1
  have hw:0<K.width x:=sub_pos.mpr (aligned_width_positive K hx)
  unfold physicalCoreFrequency movingFrequency physicalCoreWidth sliceHalfWidth
  change 2*evenRoot (β*alignedThickness K*(K.width x/alignedThickness K)/2)/(K.width x/alignedThickness K)/alignedThickness K=
    evenRoot (K.width x/2*β)/(K.width x/2)
  rw [show β*alignedThickness K*(K.width x/alignedThickness K)/2=K.width x/2*β by field_simp [he.ne']]
  field_simp [he.ne',hw.ne']
#print axioms real_lip_div_const
#print axioms core_physical_midline_lip
#print axioms core_physical_width_lip
#print axioms core_physical_frequency_lip
#print axioms core_physical_frequency_formula
end RobinFull
