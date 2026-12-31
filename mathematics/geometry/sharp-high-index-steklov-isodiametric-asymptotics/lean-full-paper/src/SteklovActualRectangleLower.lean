import SteklovRectanglePhysicalTrace
import SteklovRectangleMomentMap
import SteklovNormalizedRectangleBinding
import SteklovActualBodySpectrum
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 3000000

theorem steklov_rect_shift_zero (f : ℝ×ℝ→ℝ) : steklovRectShift 0 f=f := by funext z;change f (z+0)=f z;rw [add_zero]

theorem steklov_physical_rectangle_no_negative {a h s : ℝ} (hh : 0<h) (ha : 4*h<a)
    (hs : 0<s) (hs1 : s≤1) (M n : ℕ) (hBudget : a*stripRootEven s/(Real.pi*h)≤M)
    (hCount : 200+M<n+1) :
    ¬SteklovSmoothNegativePlane (steklovPhysicalRect a (2*h)) (s/h) (n+1) := by
  rintro ⟨f,hf⟩
  obtain ⟨c,hc,hMom⟩:=steklov_rect_moment_kernel hCount a h f
  let g:=∑ i,c i • f i
  let q:=g.val ∘ steklovCartesianCLM
  have hg : ContDiff ℝ 1 g.val:=g.property
  have hq:=steklov_cartesian_rect_pull_smooth hg
  have HL (k : ℕ×ℕ) (hk : k∈steklovEndLow) : steklovRectEndCoeff h q k=0 := by
    obtain ⟨hi,hj⟩:=Finset.mem_product.mp hk
    let i : Fin 10:=⟨k.1,Finset.mem_range.mp hi⟩
    let j : Fin 10:=⟨k.2,Finset.mem_range.mp hj⟩
    have H:=hMom (Sum.inl ((0:Fin 2),i,j))
    change steklovRectEndCoeff h (steklovRectShift (if (0:Fin 2)=0 then 0 else a-2*h) q) k=0 at H
    rwa [if_pos rfl,steklov_rect_shift_zero] at H
  have HR (k : ℕ×ℕ) (hk : k∈steklovEndLow) :
      steklovRectEndCoeff h (steklovRectShift (a-2*h) q) k=0 := by
    obtain ⟨hi,hj⟩:=Finset.mem_product.mp hk
    let i : Fin 10:=⟨k.1,Finset.mem_range.mp hi⟩
    let j : Fin 10:=⟨k.2,Finset.mem_range.mp hj⟩
    have H:=hMom (Sum.inl ((1:Fin 2),i,j))
    change steklovRectEndCoeff h (steklovRectShift (if (1:Fin 2)=0 then 0 else a-2*h) q) k=0 at H
    rwa [if_neg (by decide : (1:Fin 2)≠0)] at H
  have HM (i : ℕ) (hi : i∈Finset.range M) :
      steklovRectCoeff (a-4*h) (steklovRectShift (2*h) q) i 0+
        steklovRectCoeff (a-4*h) (steklovRectShift (2*h) q) i (2*h)=0 := by
    exact hMom (Sum.inr ⟨i,Finset.mem_range.mp hi⟩)
  have H:=steklov_full_rectangle_penalty hh ha hs hs1 M hBudget q hq
  have hLsum : ∑ k∈steklovEndLow,steklovRectEndCoeff h q k ^2=0 := Finset.sum_eq_zero (fun k hk=>by rw [HL k hk];norm_num)
  have hRsum : ∑ k∈steklovEndLow,steklovRectEndCoeff h (steklovRectShift (a-2*h) q) k ^2=0 :=
    Finset.sum_eq_zero (fun k hk=>by rw [HR k hk];norm_num)
  have hMsum : ∑ i∈Finset.range M,(steklovRectCoeff (a-4*h) (steklovRectShift (2*h) q) i 0+
      steklovRectCoeff (a-4*h) (steklovRectShift (2*h) q) i (2*h))^2=0 :=
    Finset.sum_eq_zero (fun i hi=>by rw [HM i hi];norm_num)
  simp only [hLsum,hRsum,hMsum,mul_zero,add_zero] at H
  have HT:=mul_le_mul_of_nonneg_left (steklov_rect_physical_trace_le (show 0<a by linarith) (show 0<2*h by positivity) hg.continuous)
    (div_nonneg hs.le hh.le)
  have HE:=steklov_cartesian_rect_energy (a:=a) (b:=2*h) hg
  have HNeg:=hf c hc
  change steklovSmoothActualEnergy _ g.val < (s/h)*steklovSmoothActualTrace _ g.val at HNeg
  change steklovSmoothActualEnergy _ g.val=steklovRectEnergy a (2*h) q at HE
  exact (not_lt_of_ge ((HT.trans H).trans_eq HE.symm)) HNeg

theorem steklov_actual_normalized_rectangle_lower {a h s : ℝ} (ha : 0<a) (hh : 0<h) (hThin : 4*h<2*a)
    (hs : 0<s) (hs1 : s≤1) (M n : ℕ) (hBudget : (2*a)*stripRootEven s/(Real.pi*h)≤M)
    (hCount : 200+M<n+1) :
    physicalRectangleDiameter a h*(s/h)≤steklovActualEigenvalue (physicalNormalizedRectangle a h ha hh) n := by
  let D:=physicalRectangleDiameter a h
  have hD : 0<D:=physicalRectangleDiameter_positive ha
  by_contra! H
  have HN:=steklov_actual_negative_plane_of_eigen_lt _ _ H
  rw [steklov_normalized_rectangle_affine ha hh] at HN
  have HP := (steklov_negative_affine_iff (inv_pos.mpr hD) (actualCollarFrame (h/a)) 0
    (steklovPhysicalRect (2*a) (2*h)) (D*(s/h)) (n+1)).mp HN
  rw [←mul_assoc,inv_mul_cancel₀ hD.ne',one_mul] at HP
  exact steklov_physical_rectangle_no_negative hh hThin hs hs1 M n hBudget hCount HP
#print axioms steklov_physical_rectangle_no_negative
#print axioms steklov_actual_normalized_rectangle_lower
end SharpSteklov
