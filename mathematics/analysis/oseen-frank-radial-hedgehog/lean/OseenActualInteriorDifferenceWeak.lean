import OseenActualGlobalDifferenceH1
open MeasureTheory Filter Set Metric Function
noncomputable section
namespace OseenStability
open OseenRecovery

theorem interior_difference_weak (a:ℝ) (ha:0≤a) (ha':a<1)
    (u w:V→V) (J K:V→M) (hu:H1Data u J) (hw:H1Data w K)
    (hum:∀ i,Measurable (fun x=>u x i)) (hwm:∀ i,Measurable (fun x=>w x i))
    (hJm:∀ i j,Measurable (fun x=>J x i j)) (hKm:∀ i j,Measurable (fun x=>K x i j))
    (hv0:∀ x∉innerK a,u x=w x) (hG0:∀ x∉innerK a,J x=K x) (i j:Fin 3):
    weakPartial (fun x=>differenceField u w x i) (fun x=>differenceJet J K x i j) j := by
  intro φ hφ hφc
  let ψ:V→ℝ:=fun x=>insideCutoff a ha ha' x*φ x
  obtain ⟨hψ,hψc,hψB⟩:=insideTest a ha ha' φ hφ hφc
  have hU:=hu.2.2 i j ψ hψ hψc hψB
  have hW:=hw.2.2 i j ψ hψ hψc hψB
  have hψm:MemLp ψ 2 (volume.restrict Ball):=(mem_l2_cont_compact ψ hψ.continuous hψc).mono_measure Measure.restrict_le_self
  have hψdm:MemLp (pd ψ j) 2 (volume.restrict Ball):=
    (mem_l2_cont_compact _ (pd_cont ψ hψ j) (pd_support ψ hψc j)).mono_measure Measure.restrict_le_self
  obtain ⟨hu1,hJ1⟩:=H1Data_component u J hu hum hJm
  obtain ⟨hw1,hK1⟩:=H1Data_component w K hw hwm hKm
  have hUi:Integrable (fun x=>u x i*pd ψ j x) (volume.restrict Ball):=(hu1 i).integrable_mul hψdm
  have hWi:Integrable (fun x=>w x i*pd ψ j x) (volume.restrict Ball):=(hw1 i).integrable_mul hψdm
  have hJi:Integrable (fun x=>J x i j*ψ x) (volume.restrict Ball):=(hJ1 i j).integrable_mul hψm
  have hKi:Integrable (fun x=>K x i j*ψ x) (volume.restrict Ball):=(hK1 i j).integrable_mul hψm
  change (∫ x in Ball,u x i*pd ψ j x)=-(∫ x in Ball,J x i j*ψ x) at hU
  change (∫ x in Ball,w x i*pd ψ j x)=-(∫ x in Ball,K x i j*ψ x) at hW
  have hLeft:(fun x=>differenceField u w x i*pd φ j x)=fun x=>u x i*pd ψ j x-w x i*pd ψ j x := by
    funext x
    by_cases hx:x∈innerK a
    · rw [(insideTest_same a ha ha' φ x hx j).2]
      simp [differenceField,Pi.sub_apply,sub_mul]
    · simp [differenceField,hv0 x hx]
  have hRight:(fun x=>differenceJet J K x i j*φ x)=fun x=>J x i j*ψ x-K x i j*ψ x := by
    funext x
    by_cases hx:x∈innerK a
    · rw [show ψ x=φ x from (insideTest_same a ha ha' φ x hx j).1]
      simp [differenceJet,Pi.sub_apply,sub_mul]
    · simp [differenceJet,hG0 x hx]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ball) (f:=fun x=>differenceField u w x i*pd φ j x) (fun x hx=>by
      simp [differenceField,hv0 x (fun h=>hx (innerK_subset_ball a ha' h))]),
    ←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ball) (f:=fun x=>differenceJet J K x i j*φ x) (fun x hx=>by
      simp [differenceJet,hG0 x (fun h=>hx (innerK_subset_ball a ha' h))])]
  rw [hLeft,hRight,integral_sub hUi hWi,integral_sub hJi hKi,hU,hW]
  ring

theorem interior_difference_H10 (a:ℝ) (ha:0≤a) (ha':a<1)
    (u w:V→V) (J K:V→M) (hu:H1Data u J) (hw:H1Data w K)
    (hum:∀ i,Measurable (fun x=>u x i)) (hwm:∀ i,Measurable (fun x=>w x i))
    (hJm:∀ i j,Measurable (fun x=>J x i j)) (hKm:∀ i j,Measurable (fun x=>K x i j))
    (hv0:∀ x∉innerK a,u x=w x) (hG0:∀ x∉innerK a,J x=K x):
    ordinaryH10 (differenceField u w) (differenceJet J K) := by
  obtain ⟨hv,hG⟩:=difference_components_L2 u w J K hu hw hum hwm hJm hKm
    (fun x hx=>hv0 x (fun h=>hx (innerK_subset_ball a ha' h))) (fun x hx=>hG0 x (fun h=>hx (innerK_subset_ball a ha' h)))
  refine compact_weak_H10 _ _ (innerK a) (innerK_compact a ha') (innerK_subset_ball a ha') hv hG ?_ ?_
  · intro i x hx
    by_contra hh
    apply hx
    simp [differenceField,hv0 x hh]
  · exact interior_difference_weak a ha ha' u w J K hu hw hum hwm hJm hKm hv0 hG0
#print axioms interior_difference_H10
end OseenStability
