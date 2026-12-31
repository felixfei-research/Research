import GarrigueColumnGraphNormGeneric
import GarrigueColumnPurificationOnto

noncomputable section
open scoped InnerProductSpace BigOperators Topology
open MeasureTheory Filter
namespace GarrigueFull
variable {V X κ I:Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [MeasurableSpace X] {μ:Measure X} [DecidableEq κ] [Countable κ] [Fintype I]
local notation "L" => Lp ℂ 2 μ
local notation "K" => lp (fun _:κ=>ℂ) 2
local notation "P" => Lp K 2 μ
local notation "A" => lp (fun _:κ=>V) 2

def genericPurifiedGraph (T:V→L[ℂ] L) (F:I→V→L[ℂ] L) (p:A) : P×(I→P) :=
  (purifyColumns (hilbertColumnMap T p),fun i=>purifyColumns (hilbertColumnMap (F i) p))

theorem genericPurifiedGraph_norm_sq (T:V→L[ℂ] L) (F:I→V→L[ℂ] L)
    (h:∀ z,‖z‖^2=‖T z‖^2+∑ i:I,‖F i z‖^2) (p:A) :
    ‖p‖^2=‖(genericPurifiedGraph T F p).1‖^2+∑ i:I,‖(genericPurifiedGraph T F p).2 i‖^2 := by
  rw [columnGraphNorm_decompose T F h p]
  unfold columnProbeEnergy genericPurifiedGraph
  simp only [purifyColumns_norm]

theorem genericPurifiedGraph_sub (T:V→L[ℂ] L) (F:I→V→L[ℂ] L) (p q:A) :
    genericPurifiedGraph T F (p-q)=genericPurifiedGraph T F p-genericPurifiedGraph T F q := by
  apply Prod.ext
  · change purifyColumns (hilbertColumnMap T (p-q))=_
    rw [map_sub]
    exact purifyColumnsIsometry.map_sub _ _
  · funext i
    change purifyColumns (hilbertColumnMap (F i) (p-q))=_
    rw [map_sub]
    exact purifyColumnsIsometry.map_sub _ _

theorem genericPurifiedGraph_strong_inverse (T:V→L[ℂ] L) (F:I→V→L[ℂ] L)
    (h:∀ z,‖z‖^2=‖T z‖^2+∑ i:I,‖F i z‖^2) (p:ℕ→A) (q:A)
    (hT:Tendsto (fun n=>genericPurifiedGraph T F (p n)) atTop (𝓝 (genericPurifiedGraph T F q))) :
    Tendsto p atTop (𝓝 q) := by
  let G:A→P×(I→P):=genericPurifiedGraph (κ:=κ) T F
  have hF:Tendsto (fun n=>‖(G (p n)).1-(G q).1‖^2) atTop (𝓝 0) := by
    have ht:=continuous_fst.continuousAt.tendsto.comp hT
    change Tendsto (fun n=>(G (p n)).1) atTop (𝓝 (G q).1) at ht
    simpa using (ht.sub (tendsto_const_nhds (x:=(G q).1))).norm.pow 2
  have hJ (i:I):Tendsto (fun n=>‖(G (p n)).2 i-(G q).2 i‖^2) atTop (𝓝 0) := by
    have ht:=((continuous_apply i).comp continuous_snd).continuousAt.tendsto.comp hT
    change Tendsto (fun n=>(G (p n)).2 i) atTop (𝓝 ((G q).2 i)) at ht
    simpa using (ht.sub (tendsto_const_nhds (x:=(G q).2 i))).norm.pow 2
  have hS:Tendsto (fun n=>‖p n-q‖^2) atTop (𝓝 0) := by
    simp_rw [genericPurifiedGraph_norm_sq T F h,genericPurifiedGraph_sub]
    simpa only [Finset.sum_const_zero,add_zero] using hF.add (tendsto_finset_sum _ fun i _=>hJ i)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs:=Real.continuous_sqrt.continuousAt.tendsto.comp hS
  change Tendsto (fun n=>Real.sqrt (‖p n-q‖^2)) atTop (𝓝 (Real.sqrt 0)) at hs
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs

#print axioms genericPurifiedGraph_norm_sq
#print axioms genericPurifiedGraph_strong_inverse
end GarrigueFull
