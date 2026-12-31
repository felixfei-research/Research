import LiebActualH1FermionSurjectivity

noncomputable section
open scoped ENNReal ContDiff
open MeasureTheory Filter Set Topology
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {N d:ℕ} {H K:Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "ZH" => ActualH1Ambient N d H
local notation "ZK" => ActualH1Ambient N d K

def actualGraphMap (L:H→L[ℝ] K) (z:ZH) : ZK :=
  (L.compLp z.1,fun i=>L.compLp (z.2 i))

theorem actualGraphMap_continuous (L:H→L[ℝ] K) :
    Continuous (actualGraphMap (N:=N) (d:=d) L) :=
  ((L.compLpL 2 volume).continuous.comp continuous_fst).prodMk
    (continuous_pi fun i=>(L.compLpL 2 volume).continuous.comp ((continuous_apply i).comp continuous_snd))

theorem actualGraphMap_comp (L:H→L[ℝ] K) (R:K→L[ℝ] H) (h:∀ x,R (L x)=x) (z:ZH) :
    actualGraphMap R (actualGraphMap L z)=z := by
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [R.coeFn_compLp (L.compLp z.1),L.coeFn_compLp z.1] with x hx hy
    change (R.compLp (L.compLp z.1)) x=z.1 x
    rw [hx,hy,h]
  · funext i
    apply Lp.ext
    filter_upwards [R.coeFn_compLp (L.compLp (z.2 i)),L.coeFn_compLp (z.2 i)] with x hx hy
    change (R.compLp (L.compLp (z.2 i))) x=z.2 i x
    rw [hx,hy,h]

def actualH1TestMap {Ω:Set X} (L:H→L[ℝ] K) (f:ActualH1SmoothTest (H:=H) Ω) :
    ActualH1SmoothTest (H:=K) Ω where
  value:=L ∘ f.value
  smooth:=L.contDiff.comp f.smooth
  compact:=f.compact.comp_left L.map_zero
  supported:=by
    apply (closure_mono (s:=Function.support (L ∘ f.value)) (t:=Function.support f.value) ?_).trans f.supported
    intro x hx
    by_contra h
    exact hx (by simp [Function.comp_def,Function.notMem_support.mp h])

theorem actualH1TestMap_ambient {Ω:Set X} (L:H→L[ℝ] K) (f:ActualH1SmoothTest (H:=H) Ω) :
    (actualH1TestMap L f).ambient=actualGraphMap L f.ambient := by
  have hJ i x : (actualH1TestMap L f).jet i x=L (f.jet i x) := by
    unfold ActualH1SmoothTest.jet actualH1TestMap
    rw [fderiv_comp x L.differentiableAt (f.smooth.differentiable (by simp) x),L.fderiv]
    rfl
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [(actual_H1_test_memLp (actualH1TestMap L f)).1.coeFn_toLp,
      L.coeFn_compLp f.ambient.1,(actual_H1_test_memLp f).1.coeFn_toLp] with x hx hy hz
    change ((actual_H1_test_memLp (actualH1TestMap L f)).1.toLp (actualH1TestMap L f).value) x=
      (L.compLp f.ambient.1) x
    rw [hx,hy]
    change L (f.value x)=L (f.ambient.1 x)
    exact congrArg L hz.symm
  · funext i
    apply Lp.ext
    filter_upwards [((actual_H1_test_memLp (actualH1TestMap L f)).2 i).coeFn_toLp,
      L.coeFn_compLp (f.ambient.2 i),((actual_H1_test_memLp f).2 i).coeFn_toLp] with x hx hy hz
    change (((actual_H1_test_memLp (actualH1TestMap L f)).2 i).toLp ((actualH1TestMap L f).jet i)) x=
      (L.compLp (f.ambient.2 i)) x
    rw [hx,hy,hJ]
    exact congrArg L hz.symm

theorem actualGraphMap_H1 {Ω:Set X} (L:H→L[ℝ] K) {z:ZH} (hz:z∈actualH1ZeroSet Ω) :
    actualGraphMap L z∈actualH1ZeroSet Ω := by
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp hz
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun n=>actualGraphMap L (s n),?_,(actualGraphMap_continuous L).continuousAt.tendsto.comp ht⟩
  intro n
  obtain ⟨f,hf⟩:=hs n
  exact ⟨actualH1TestMap L f,by rw [actualH1TestMap_ambient,hf]⟩

#print axioms actualGraphMap_continuous
#print axioms actualGraphMap_comp
#print axioms actualH1TestMap_ambient
#print axioms actualGraphMap_H1
end GarrigueFull
