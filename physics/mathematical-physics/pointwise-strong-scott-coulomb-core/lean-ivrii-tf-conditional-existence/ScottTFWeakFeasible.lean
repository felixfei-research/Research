import ScottTFWeakEnergy

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1600000

theorem tf_weak_test_indicator_integrable {f:X→ℝ}
    (hf:MemLp f (ENNReal.ofReal (5/3:ℝ)) volume)
    (S:Set X)(hS:MeasurableSet S)(hSf:(volume:Measure X) S≠⊤):
    Integrable (S.indicator f) volume:=by
  let ψ:=S.indicator (fun _:X=>(1:ℝ))
  have hψ:MemLp ψ (ENNReal.ofReal (5/2:ℝ)) volume:=memLp_indicator_const _ hS 1 (Or.inr hSf)
  have hh:(5/3:ℝ).HolderConjugate (5/2:ℝ):=Real.holderConjugate_iff.mpr (by norm_num)
  letI:ENNReal.HolderConjugate (ENNReal.ofReal (5/3:ℝ)) (ENNReal.ofReal (5/2:ℝ)):=hh.ennrealOfReal
  have H:=hf.integrable_mul hψ
  have E:S.indicator f=f*ψ:=by
    funext x;by_cases hx:x∈S <;> simp [ψ,hx]
  rw [E];exact H

/-- A measurable L5/3 weak limit of nonnegative densities is nonnegative
almost everywhere: the indicator of every bounded negative subset is
an admissible weak test. -/
theorem tf_weak_limit_nonnegative {u:ℕ→X→ℝ}{f:X→ℝ}
    (hu:∀ n,TFDensity (u n))(hm:Measurable f)(hf:MemLp f (ENNReal.ofReal (5/3:ℝ)) volume)
    (hweak:TFWeakTests u f):
    ∀ᵐ x:X ∂volume,0≤f x:=by
  have hnull:∀ n:ℕ,(volume:Measure X) (ball (0:X) n ∩ {x|f x<0})=0:=by
    intro n
    let S:=ball (0:X) n ∩ {x|f x<0}
    have hS:MeasurableSet S:=measurableSet_ball.inter (measurableSet_lt hm measurable_const)
    have hSf:(volume:Measure X) S≠⊤:=ne_of_lt ((measure_mono (inter_subset_left:S⊆ball (0:X) n)).trans_lt measure_ball_lt_top)
    by_contra hn
    let ψ:=S.indicator (fun _:X=>(1:ℝ))
    have hψ:MemLp ψ (ENNReal.ofReal (5/2:ℝ)) volume:=memLp_indicator_const _ hS 1 (Or.inr hSf)
    have H:=hweak ψ hψ
    have h0:0≤∫ x,f x*ψ x:=ge_of_tendsto H (Filter.Eventually.of_forall (fun m=>integral_nonneg (fun x=>mul_nonneg ((hu m).nonneg x) (by
      by_cases hx:x∈S <;> simp [ψ,hx]))))
    have hE: (fun x=>f x*ψ x)=S.indicator f:=by funext x;by_cases hx:x∈S <;> simp [ψ,hx]
    rw [hE] at h0
    have hI:Integrable (S.indicator f):=tf_weak_test_indicator_integrable hf S hS hSf
    have hp:∀ x:X,0≤ -(S.indicator f x):=by
      intro x;by_cases hx:x∈S
      · rw [Set.indicator_of_mem hx];exact neg_nonneg.mpr hx.2.le
      · simp [Set.indicator_of_notMem hx]
    have hSupp:S⊆Function.support (fun x=> -(S.indicator f x)):=by
      intro x hx;rw [Function.mem_support,Set.indicator_of_mem hx];exact (neg_pos.mpr hx.2).ne'
    have hPos:0<∫ x,-(S.indicator f x):=(integral_pos_iff_support_of_nonneg hp hI.neg).mpr
      ((pos_iff_ne_zero.mpr hn).trans_le (measure_mono hSupp))
    rw [integral_neg] at hPos
    linarith
  rw [ae_iff]
  have E:({x:X|¬0≤f x})=⋃ n:ℕ,ball (0:X) n ∩ {x|f x<0}:=by
    ext x
    simp only [Set.mem_setOf_eq,not_le,Set.mem_iUnion,Set.mem_inter_iff]
    constructor
    · intro hx;obtain ⟨n,hn⟩:=exists_nat_gt (dist x (0:X))
      exact ⟨n,Metric.mem_ball.mpr hn,hx⟩
    · rintro ⟨_,_,h⟩;exact h
  rw [E,measure_iUnion_null_iff]
  exact hnull

/-- The nonnegative representative of a weak limit is an actual
admissible capped-mass TF density, even when its L1 integrability is
not assumed. The mass may drop before using the mass-saturation theorem. -/
theorem tf_weak_limit_feasible {u:ℕ→X→ℝ}{f:X→ℝ}{N:ℝ}
    (hu:∀ n,TFDensity (u n))(hm:Measurable f)(hf:MemLp f (ENNReal.ofReal (5/3:ℝ)) volume)
    (hmass:∀ n,(∫ x,u n x)≤N)(hweak:TFWeakTests u f):
    ∃ g:X→ℝ,TFDensity g ∧ f=ᵐ[volume] g ∧ (∫ x,g x)≤N ∧ TFWeakTests u g:=by
  let g:=fun x:X=>max 0 (f x)
  have hg0:∀ x:X,0≤g x:=fun x=>le_max_left _ _
  have hgm:Measurable g:=measurable_const.max hm
  have hfg:f=ᵐ[volume] g:=(tf_weak_limit_nonnegative hu hm hf hweak).mono (fun x hx=>(max_eq_right hx).symm)
  have hgLp:MemLp g (ENNReal.ofReal (5/3:ℝ)) volume:=by
    apply hf.mono' hgm.aestronglyMeasurable
    filter_upwards [hfg] with x hx
    rw [Real.norm_of_nonneg (hg0 x),←hx]
  have hwg:TFWeakTests u g:=by
    intro ψ hψ
    have H:=hweak ψ hψ
    have E:(∫ x,f x*ψ x)=∫ x,g x*ψ x:=integral_congr_ae (hfg.mono (fun x hx=>by change f x*ψ x=g x*ψ x;rw [hx]))
    rw [E] at H
    exact H
  have hN:0≤N:=(integral_nonneg (hu 0).nonneg).trans (hmass 0)
  let S:=fun n:ℕ=>ball (0:X) n
  have hS:∀ n,MeasurableSet (S n):=fun _=>measurableSet_ball
  have hSf:∀ n,(volume:Measure X) (S n)≠⊤:=fun _=>measure_ball_lt_top.ne
  have hI:∀ n,Integrable ((S n).indicator g):=fun n=>tf_weak_test_indicator_integrable hgLp (S n) (hS n) (hSf n)
  have hcap:∀ n,(∫ x,(S n).indicator g x)≤N:=by
    intro n
    let ψ:=(S n).indicator (fun _:X=>(1:ℝ))
    have hψ:MemLp ψ (ENNReal.ofReal (5/2:ℝ)) volume:=memLp_indicator_const _ (hS n) 1 (Or.inr (hSf n))
    have H:=hwg ψ hψ
    have E:∀ v:X→ℝ,(fun x=>v x*ψ x)=(S n).indicator v:=by
      intro v;funext x;by_cases hx:x∈S n <;> simp [ψ,hx]
    simp only [E] at H
    apply le_of_tendsto H
    filter_upwards with m
    apply (integral_mono ((hu m).int.indicator (hS n)) (hu m).int ?_).trans (hmass m)
    intro x
    by_cases hx:x∈S n
    · simp [hx]
    · simp [hx,(hu m).nonneg x]
  let G:=fun n:ℕ=>fun x:X=>ENNReal.ofReal ((S n).indicator g x)
  have hG:∀ n,Measurable (G n):=fun n=>(hgm.indicator (hS n)).ennreal_ofReal
  have hmono:Monotone G:=by
    intro a b hab x
    apply ENNReal.ofReal_le_ofReal
    by_cases ha:x∈S a
    · have hb:x∈S b:=ball_subset_ball (by exact_mod_cast hab) ha
      simp [Set.indicator_of_mem ha,Set.indicator_of_mem hb]
    · rw [Set.indicator_of_notMem ha]
      by_cases hb:x∈S b <;> simp [hb,hg0 x]
  have hSup:∀ x:X,(⨆ n,G n x)=ENNReal.ofReal (g x):=by
    intro x
    apply le_antisymm
    · apply iSup_le
      intro n
      apply ENNReal.ofReal_le_ofReal
      by_cases hx:x∈S n <;> simp [G,hx,hg0 x]
    · obtain ⟨n,hn⟩:=exists_nat_gt (dist x (0:X))
      have hx:x∈S n:=Metric.mem_ball.mpr hn
      apply le_iSup_of_le n
      simp [G,hx]
  have hAE:∀ n:ℕ,0≤ᵐ[volume] (S n).indicator g:=fun n=>ae_of_all _ (fun x=>by by_cases hx:x∈S n <;> simp [hx,hg0 x])
  have hLin: (∫⁻ x,ENNReal.ofReal (g x))≤ENNReal.ofReal N:=by
    rw [show (fun x=>ENNReal.ofReal (g x))=fun x=>⨆ n,G n x by funext x;exact (hSup x).symm,lintegral_iSup hG hmono]
    apply iSup_le
    intro n
    dsimp [G]
    rw [←ofReal_integral_eq_lintegral_ofReal (hI n) (hAE n)]
    exact ENNReal.ofReal_le_ofReal (hcap n)
  have hgI:Integrable g:=⟨hgm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hg0)).mpr (hLin.trans_lt ENNReal.ofReal_lt_top)⟩
  have hgmass:(∫ x,g x)≤N:=by
    rw [←ofReal_integral_eq_lintegral_ofReal hgI (ae_of_all _ hg0)] at hLin
    exact (ENNReal.ofReal_le_ofReal_iff hN).mp hLin
  exact ⟨g,⟨hg0,hgm,hgI,hgLp⟩,hfg,hgmass,hwg⟩

end
end ScottKinetic
#print axioms ScottKinetic.tf_weak_test_indicator_integrable
#print axioms ScottKinetic.tf_weak_limit_nonnegative
#print axioms ScottKinetic.tf_weak_limit_feasible
