import MZH8SemigroupDerivative
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MZResidue
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def h8GeneratorRelation (B : V →L[ℂ] V) : Submodule ℂ (V×V) :=
  LinearMap.ker ((ContinuousLinearMap.fst ℂ V V) -
    B.comp (ContinuousLinearMap.fst ℂ V V-ContinuousLinearMap.snd ℂ V V)).toLinearMap

theorem h8GeneratorRelation_graph (B : V →L[ℂ] V) (hB : Function.Injective B) :
    (h8GeneratorRelation B).toLinearPMap.graph=h8GeneratorRelation B := by
  apply Submodule.toLinearPMap_graph_eq
  intro x hx hx0
  change x.1-B (x.1-x.2)=0 at hx
  rw [hx0,zero_sub,zero_sub,map_neg,neg_neg] at hx
  apply hB
  rwa [map_zero]

theorem h8GeneratedBy_actual_graph (S : ℝ→V→L[ℂ] V)
    (hS : MZRawDyson.SemigroupOnPositive S) (hc : ∀ t≥0,∀ v, ‖S t v‖≤‖v‖) :
    let B := singularEmbedding S hS hc
    (h8GeneratorRelation B).toLinearPMap.IsClosed ∧
    MZRawDyson.GeneratedBy (h8GeneratorRelation B).toLinearPMap S := by
  intro B
  have hB := generatorLaplaceOne_injective S hS.1 hc hS.2.2 hS.2.1
  have he := h8GeneratorRelation_graph B hB
  constructor
  · change IsClosed (↑(h8GeneratorRelation B).toLinearPMap.graph : Set (V×V))
    rw [he]
    exact isClosed_singleton.preimage (show Continuous (fun x : V×V => x.1-B (x.1-x.2)) from
      continuous_fst.sub (B.continuous.comp (continuous_fst.sub continuous_snd)))
  · intro x y
    rw [he]
    change x-B (x-y)=0 ↔ InGeneratorGraph S x y
    rw [sub_eq_zero]
    simpa only [singularEmbedding,generatorLaplaceOne_apply,actualResolventCLM_apply,one_smul]
      using (generatorGraph_iff_resolvent S hS.1 hc hS.2.2 hS.2.1 1 (by norm_num) x y).symm

set_option maxHeartbeats 1300000 in
theorem h8_path_variation
    (A : V→ₗ.[ℂ] V) (hA : A.IsClosed)
    (S : ℝ→V→L[ℂ] V) (hS : MZRawDyson.SemigroupOnPositive S)
    (hc : ∀ t≥0,∀ x, ‖S t x‖≤‖x‖) (hG : MZRawDyson.GeneratedBy A S)
    (z dz Az : ℝ→V) (hz : Continuous z)
    (t : ℝ) (ht : 0≤t)
    (hD : ∀ s∈Ioo 0 t, HasDerivAt z (dz s) s)
    (hAz : ∀ s∈Ioo 0 t, (z s,Az s)∈A.graph)
    (M : ℝ) (hb : ∀ s∈Ioo 0 t, ‖dz s-Az s‖≤M) :
    ‖z t-S t (z 0)‖≤M*t := by
  by_cases hzero : t=0
  · subst t
    simp [hS.2.1]
  have ht' : 0<t := lt_of_le_of_ne ht (Ne.symm hzero)
  let clamp := MZRawDyson.cutTime t
  let J := fun p : ℝ×V => S (clamp p.1) p.2
  have hJ : Continuous J := MZRawDyson.joint_clamped S hS ht (C:=1) (by norm_num)
    (fun s hs v=>by simpa using hc s hs.1 v)
  let f := fun s : ℝ => J (t-s,z s)
  have hf : Continuous f :=
    hJ.comp ((continuous_const.sub continuous_id).prodMk hz)
  have hd (s) (hs : s∈Ioo 0 t) : HasDerivAt f (S (t-s) (dz s-Az s)) s := by
    have htS : 0<t-s := sub_pos.mpr hs.2
    let F := fun r : ℝ => J (t-r,z s)
    have hF : HasDerivAt F (-(S (t-s) (Az s))) s := by
      have hQ := h8_generator_orbit_deriv A hA S hS hG (hAz s hs) (t-s) htS
      have hTime := (hasDerivAt_const s t).sub (hasDerivAt_id s)
      have hComp := hQ.scomp s hTime
      have hComp' : HasDerivAt (fun r : ℝ => feedbackOrbit S (z s) (t-r)) (-(S (t-s) (Az s))) s := by
        simpa only [zero_sub,neg_smul,one_smul,Function.comp_def,id_eq] using hComp
      apply hComp'.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      have hp : t-r∈Icc 0 t := ⟨sub_nonneg.mpr hr.2.le,by linarith [hr.1]⟩
      change S (clamp (t-r)) (z s)=feedbackOrbit S (z s) (t-r)
      rw [show clamp (t-r)=t-r from observed_cutTime_eq t _ hp,h8_orbit_unfold S (z s) _ hp.1]
    have hW : HasDerivAt (fun r=>f r-F r) (S (t-s) (dz s)) s := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hSlope := hasDerivAt_iff_tendsto_slope.mp (hD s hs)
      have hTimes : Tendsto (fun r : ℝ=> t-r) (𝓝[≠] s) (𝓝 (t-s)) :=
        ((continuous_const.sub continuous_id).tendsto s).mono_left nhdsWithin_le_nhds
      have hi := (hJ.tendsto (t-s,dz s)).comp (hTimes.prodMk_nhds hSlope)
      have hC : clamp (t-s)=t-s := observed_cutTime_eq t _ ⟨htS.le,by linarith [hs.1]⟩
      change Tendsto (fun r=>J (t-r,slope z s r)) _ (𝓝 (S (clamp (t-s)) (dz s))) at hi
      rw [hC] at hi
      apply hi.congr
      intro r
      have hZ : f s-F s=0 := sub_self _
      change J (t-r,(r-s)⁻¹ • (z r-z s))=(r-s)⁻¹ • (f r-F r-(f s-F s))
      rw [hZ,sub_zero]
      change S (clamp (t-r)) ((r-s)⁻¹ • (z r-z s))=
        (r-s)⁻¹ • (S (clamp (t-r)) (z r)-S (clamp (t-r)) (z s))
      rw [ContinuousLinearMap.map_smul_of_tower,map_sub]
    have hAdd := hW.add hF
    have hh : (fun r=>f r-F r)+F=f := by
      funext r
      exact sub_add_cancel (f r) (F r)
    rwa [hh,← sub_eq_add_neg,← map_sub] at hAdd
  let C : Set (ℝ×ℝ) := {s | ‖f s.2-f s.1‖ ≤ M*(s.2-s.1)}
  have hC : IsClosed C := isClosed_le
    (((hf.comp continuous_snd).sub (hf.comp continuous_fst)).norm)
    (continuous_const.mul (continuous_snd.sub continuous_fst))
  let Aset : Set (ℝ×ℝ) := {s | s.1∈Ioo (0:ℝ) t ∧ s.2∈Ioo 0 t ∧ s.1≤s.2}
  have hh : Aset⊆C := by
    rintro ⟨a,b⟩ ⟨ha,hb',hab⟩
    change ‖f b-f a‖ ≤ M*(b-a)
    exact norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs=>(hd s ⟨ha.1.trans_le hs.1,hs.2.trans_lt hb'.2⟩).hasDerivWithinAt)
      (fun s hs=>(hc _ (sub_nonneg.mpr (hs.2.le.trans hb'.2.le)) _).trans
        (hb s ⟨ha.1.trans_le hs.1,hs.2.trans hb'.2⟩)) b ⟨hab,le_rfl⟩
  have hlim : (0,t)∈closure Aset := by
    let k := fun n : ℕ => t/(4*((n:ℝ)+1))
    have hk0 : Tendsto k atTop (𝓝 0) := by
      have hN := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (t/4)
      rw [mul_zero] at hN
      apply hN.congr
      intro n
      dsimp [k]
      field_simp
    have hv : Tendsto (fun n=> (k n,t-k n)) atTop (𝓝 (0,t)) := by
      simpa using hk0.prodMk_nhds ((tendsto_const_nhds (x:=t)).sub hk0)
    apply isClosed_closure.mem_of_tendsto hv
    exact Eventually.of_forall (fun n => by
      apply subset_closure
      have hp : 0<k n := by dsimp [k]; positivity
      have hq : k n≤t/4 := by
        dsimp [k]
        apply div_le_div_of_nonneg_left ht (by norm_num)
        have hN : 0 ≤ (n:ℝ) := by positivity
        linarith
      exact ⟨⟨hp,by linarith⟩,⟨by linarith,by linarith⟩,by linarith⟩)
  have he := hC.closure_subset (closure_mono hh hlim)
  change ‖f t-f 0‖≤M*(t-0) at he
  have hf0 : f 0=S t (z 0) := by
    change S (clamp (t-0)) (z 0)=_
    rw [sub_zero,show clamp t=t from observed_cutTime_eq t t ⟨ht,le_rfl⟩]
  have hft : f t=z t := by
    change S (clamp (t-t)) (z t)=_
    rw [sub_self,show clamp 0=0 from observed_cutTime_eq t 0 ⟨le_rfl,ht⟩,hS.2.1]
  rwa [hf0,hft,sub_zero] at he

#print axioms h8GeneratedBy_actual_graph
#print axioms h8_path_variation
end MZResidue
