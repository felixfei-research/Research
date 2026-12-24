import LiebActualH1FermionTheorem

/-! The actual smooth compactly supported jet core is a real
linear subspace; its H¹ closure is a closed real linear subspace. -/
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators ContDiff
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "Z" => ActualH1Ambient N d H

def actualH1TestAdd {Ω : Set X} (f g : ActualH1SmoothTest (H:=H) Ω) : ActualH1SmoothTest (H:=H) Ω where
  value:=fun x=>f.value x+g.value x
  smooth:=f.smooth.add g.smooth
  compact:=f.compact.add g.compact
  supported:=tsupport_add.trans (union_subset f.supported g.supported)

def actualH1TestScale {Ω : Set X} (a:ℝ) (f : ActualH1SmoothTest (H:=H) Ω) : ActualH1SmoothTest (H:=H) Ω where
  value:=fun x=>a • f.value x
  smooth:=f.smooth.const_smul a
  compact:=f.compact.smul_left
  supported:=by
    apply (closure_mono (s:=Function.support (fun x=>a • f.value x)) (t:=Function.support f.value) ?_).trans f.supported
    intro x hx
    by_contra h
    exact hx (by simp [Function.notMem_support.mp h])

theorem actual_H1_test_add_ambient {Ω : Set X} (f g : ActualH1SmoothTest (H:=H) Ω) :
    (actualH1TestAdd f g).ambient=f.ambient+g.ambient := by
  have hJ i x : (actualH1TestAdd f g).jet i x=f.jet i x+g.jet i x := by
    unfold ActualH1SmoothTest.jet actualH1TestAdd
    change fderiv ℝ (f.value+g.value) x _=_
    rw [fderiv_add (f.smooth.differentiable (by simp) x) (g.smooth.differentiable (by simp) x)]
    rfl
  apply Prod.ext
  · apply Lp.ext
    exact ((actual_H1_test_memLp (actualH1TestAdd f g)).1.coeFn_toLp).trans
      ((Lp.coeFn_add f.ambient.1 g.ambient.1).trans ((actual_H1_test_memLp f).1.coeFn_toLp.add
        (actual_H1_test_memLp g).1.coeFn_toLp)).symm
  · funext i
    apply Lp.ext
    have h: ((actualH1TestAdd f g).ambient.2 i : X→H)=ᵐ[volume] (actualH1TestAdd f g).jet i :=
      ((actual_H1_test_memLp (actualH1TestAdd f g)).2 i).coeFn_toLp
    have he : (actualH1TestAdd f g).jet i=ᵐ[volume] (fun x=>f.jet i x+g.jet i x) := Eventually.of_forall (hJ i)
    exact h.trans (he.trans
      ((Lp.coeFn_add (f.ambient.2 i) (g.ambient.2 i)).trans
        (((actual_H1_test_memLp f).2 i).coeFn_toLp.add ((actual_H1_test_memLp g).2 i).coeFn_toLp)).symm)

theorem actual_H1_test_scale_ambient {Ω : Set X} (a:ℝ) (f : ActualH1SmoothTest (H:=H) Ω) :
    (actualH1TestScale a f).ambient=a • f.ambient := by
  have hJ i x : (actualH1TestScale a f).jet i x=a • f.jet i x := by
    unfold ActualH1SmoothTest.jet actualH1TestScale
    change fderiv ℝ (a • f.value) x _=_
    rw [fderiv_const_smul (f.smooth.differentiable (by simp) x)]
    rfl
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [(actual_H1_test_memLp (actualH1TestScale a f)).1.coeFn_toLp,
      Lp.coeFn_smul a f.ambient.1,(actual_H1_test_memLp f).1.coeFn_toLp] with x hx hy hz
    change ((actual_H1_test_memLp (actualH1TestScale a f)).1.toLp (actualH1TestScale a f).value) x=(a • f.ambient.1) x
    rw [hx,hy]
    change a • f.value x=a • f.ambient.1 x
    rw [show f.ambient.1 x=f.value x from hz]
  · funext i
    apply Lp.ext
    filter_upwards [((actual_H1_test_memLp (actualH1TestScale a f)).2 i).coeFn_toLp,
      Lp.coeFn_smul a (f.ambient.2 i),((actual_H1_test_memLp f).2 i).coeFn_toLp] with x hx hy hz
    change (actualH1TestScale a f).ambient.2 i x=(a • f.ambient.2 i) x
    change (((actual_H1_test_memLp (actualH1TestScale a f)).2 i).toLp ((actualH1TestScale a f).jet i)) x=(a • f.ambient.2 i) x
    rw [hx,hy,hJ]
    change a • f.jet i x=a • f.ambient.2 i x
    rw [show f.ambient.2 i x=f.jet i x from hz]

def actualH1SmoothCoreSubmodule (Ω : Set X) : Submodule ℝ Z where
  carrier:=Set.range (ActualH1SmoothTest.ambient (Ω:=Ω) (H:=H))
  zero_mem':=by
    let f:ActualH1SmoothTest (H:=H) Ω:=⟨fun _=>0,contDiff_const,HasCompactSupport.zero,by change tsupport (0:X→H) ⊆ Ω; unfold tsupport; simp⟩
    refine ⟨f,?_⟩
    apply Prod.ext
    · apply Lp.ext
      exact (actual_H1_test_memLp f).1.coeFn_toLp.trans (Lp.coeFn_zero H 2 volume).symm
    · funext i
      apply Lp.ext
      have h : f.jet i=0 := by funext x; simp [f,ActualH1SmoothTest.jet]
      rw [show f.ambient.2 i=((actual_H1_test_memLp f).2 i).toLp (f.jet i) from rfl]
      have he : f.jet i=ᵐ[volume] (0:X→H) := Eventually.of_forall (congrFun h)
      exact ((actual_H1_test_memLp f).2 i).coeFn_toLp.trans (he.trans (Lp.coeFn_zero H 2 volume).symm)
  add_mem':=by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩; exact ⟨actualH1TestAdd f g,actual_H1_test_add_ambient f g⟩
  smul_mem':=by rintro a _ ⟨f,rfl⟩; exact ⟨actualH1TestScale a f,actual_H1_test_scale_ambient a f⟩

def actualH1ZeroSubmodule (Ω : Set X) : Submodule ℝ Z :=
  (actualH1SmoothCoreSubmodule (H:=H) Ω).topologicalClosure

theorem actual_H1_zero_submodule_coe (Ω : Set X) :
    (actualH1ZeroSubmodule (H:=H) Ω : Set Z)=actualH1ZeroSet (H:=H) Ω := rfl

theorem actual_H1_zero_closed (Ω : Set X) : IsClosed (actualH1ZeroSet (H:=H) Ω) := isClosed_closure

#print axioms actual_H1_test_add_ambient
#print axioms actual_H1_test_scale_ambient
#print axioms actual_H1_zero_submodule_coe
#print axioms actual_H1_zero_closed
end LiebFiniteSpinSewing
