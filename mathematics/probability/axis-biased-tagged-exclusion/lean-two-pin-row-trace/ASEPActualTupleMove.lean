import ASEPActualTupleOrdering
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem tupleMove_injective {n:ℕ} (x:Fin n→Site) (hx:Function.Injective x) (i:Fin n) (y:Site)
    (hy:y∉tupleCloud x):Function.Injective (Function.update x i y):=by
  intro j k h
  by_cases hj:j=i
  · subst j
    by_cases hk:k=i
    · exact hk.symm
    · rw [Function.update_self,Function.update_of_ne hk] at h
      exact False.elim (hy ((tupleCloud_mem x y).2 ⟨k,h.symm⟩))
  · by_cases hk:k=i
    · subst k;rw [Function.update_of_ne hj,Function.update_self] at h
      exact False.elim (hy ((tupleCloud_mem x y).2 ⟨j,h⟩))
    · rw [Function.update_of_ne hj,Function.update_of_ne hk] at h
      exact hx h

theorem tupleMove_collision {n:ℕ} (x:Fin n→Site) (i:Fin n) (y:Site)
    (hy:y∈tupleCloud x) (hne:y≠x i):¬Function.Injective (Function.update x i y):=by
  obtain ⟨j,hj⟩:=(tupleCloud_mem x y).1 hy
  have hji:j≠i:=by intro h;subst j;exact hne hj.symm
  intro hinj
  apply hji
  apply hinj
  rw [Function.update_of_ne hji,Function.update_self,hj]

theorem tupleMove_cloud {n:ℕ} (x:Fin n→Site) (hx:Function.Injective x) (i:Fin n) (y:Site)
    (hy:y∉tupleCloud x):tupleCloud (Function.update x i y)=swapSet (x i) y (tupleCloud x):=by
  ext z
  rw [tupleCloud_mem,swapSet_mem]
  have hi:x i∈tupleCloud x:=(tupleCloud_mem x _).2 ⟨i,rfl⟩
  have hxy:x i≠y:=fun h=>hy (h ▸ hi)
  by_cases hz:z=y
  · subst z
    rw [Equiv.swap_apply_right]
    exact ⟨fun _=>hi,fun _=>⟨i,Function.update_self i y x⟩⟩
  · by_cases hzx:z=x i
    · subst z
      rw [Equiv.swap_apply_left]
      constructor
      · rintro ⟨j,hj⟩
        by_cases hji:j=i
        · subst j;rw [Function.update_self] at hj;exact False.elim (hxy hj.symm)
        · rw [Function.update_of_ne hji] at hj
          exact False.elim (hji (hx hj))
      · exact fun h=>False.elim (hy h)
    · rw [Equiv.swap_apply_of_ne_of_ne hzx hz,tupleCloud_mem]
      constructor
      · rintro ⟨j,hj⟩
        by_cases hji:j=i
        · subst j;rw [Function.update_self] at hj;exact False.elim (hz hj.symm)
        · rw [Function.update_of_ne hji] at hj;exact ⟨j,hj⟩
      · rintro ⟨j,hj⟩
        have hji:j≠i:=by intro h;subst j;exact hzx hj.symm
        exact ⟨j,(Function.update_of_ne hji y x).trans hj⟩

theorem tupleMove_noncollision_value {n:ℕ} (f:Finset Site→ℂ) (x:Fin n→Site) (hx:Function.Injective x)
    (i:Fin n) (y:Site) (hy:y∉tupleCloud x):
    tupleZeroExtension f x-tupleZeroExtension f (Function.update x i y)=
      (f (tupleCloud x)-f (swapSet (x i) y (tupleCloud x)))/(Real.sqrt (n.factorial:ℝ):ℂ):=by
  unfold tupleZeroExtension
  rw [if_pos hx,if_pos (tupleMove_injective x hx i y hy),tupleMove_cloud x hx i y hy,sub_div]

theorem tupleMove_collision_value {n:ℕ} (f:Finset Site→ℂ) (x:Fin n→Site) (hx:Function.Injective x)
    (i:Fin n) (y:Site) (hy:y∈tupleCloud x) (hne:y≠x i):
    tupleZeroExtension f x-tupleZeroExtension f (Function.update x i y)=
      f (tupleCloud x)/(Real.sqrt (n.factorial:ℝ):ℂ):=by
  unfold tupleZeroExtension
  rw [if_pos hx,if_neg (tupleMove_collision x i y hy hne),sub_zero]

#print axioms tupleMove_cloud
#print axioms tupleMove_collision_value
#print axioms tupleMove_noncollision_value
end
end ASEPTwoPin
