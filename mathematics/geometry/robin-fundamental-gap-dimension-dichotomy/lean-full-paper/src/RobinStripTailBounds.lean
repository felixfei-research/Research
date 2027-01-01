import RobinStripLimitTail
import RobinCompactIntervalTrim
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 2000000
theorem strip_tail_bounds (s:StripLimitData) {l t δ:ℝ} (hlt:l<t) (hδ:0<δ) (hIJ:Icc (l-δ) (t+δ)⊆s.J) :
    ∃ N:ℕ,∃ C:ℝ,0≤C ∧
      (∀ n x,x∈Icc (l-δ) (t+δ)→localizedAxial ((s.tail N).K n) ((s.tail N).β n) ((s.tail N).hβ n) x∈Ioo (0:ℝ) 1) ∧
      (∀ n x,x∈Icc l t→1/2≤localizedWidth ((s.tail N).K n) ((s.tail N).β n) ((s.tail N).hβ n) x) ∧
      (∀ n i x,x∈Icc l t→|localizedPotential ((s.tail N).K n) ((s.tail N).β n) ((s.tail N).hβ n) x-
        (alignedLocalizationRadius ((s.tail N).K n) ((s.tail N).β n))^2*((s.tail N).E n i-alignedThreshold ((s.tail N).K n) ((s.tail N).β n))|≤C) ∧
      ∀ x∈Icc l t,|s.q x-s.e₀|≤C := by
  have hI:Icc l t⊆Icc (l-δ) (t+δ):=fun x hx=>⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hl:s.J l:=hIJ (hI ⟨le_rfl,hlt.le⟩)
  have ht:s.J t:=hIJ (hI ⟨hlt.le,le_rfl⟩)
  have hL:l-δ∈s.J:=hIJ ⟨le_rfl,by linarith⟩
  have hT:t+δ∈s.J:=hIJ ⟨by linarith,le_rfl⟩
  obtain ⟨M,hM⟩:=isCompact_Icc.exists_bound_of_continuousOn ((s.qcont.sub continuousOn_const).mono (hI.trans hIJ))
  have HS:=s.hS _ _ hL hT
  have HR:∀ᶠ n in atTop,∀ x∈Icc l t,|localizedRoof (s.K n) (s.β n) (s.hβ n) x-(s.a*x+s.b+1)|<1/4:=by
    have H:=Metric.tendstoUniformlyOn_iff.mp (s.hRoof l t hl ht) (1/4) (by norm_num)
    filter_upwards [H] with n hn x hx
    simpa [Real.dist_eq,abs_sub_comm] using hn x hx
  have HF:∀ᶠ n in atTop,∀ x∈Icc l t,|localizedFloor (s.K n) (s.β n) (s.hβ n) x-(s.a*x+s.b)|<1/4:=by
    have H:=Metric.tendstoUniformlyOn_iff.mp (s.hFloor l t hl ht) (1/4) (by norm_num)
    filter_upwards [H] with n hn x hx
    simpa [Real.dist_eq,abs_sub_comm] using hn x hx
  have HQ:∀ᶠ n in atTop,∀ x∈Icc l t,|localizedPotential (s.K n) (s.β n) (s.hβ n) x-s.q x|<1:=by
    have H:=Metric.tendstoUniformlyOn_iff.mp (s.hQ l t hl ht) 1 zero_lt_one
    filter_upwards [H] with n hn x hx
    simpa [Real.dist_eq,abs_sub_comm] using hn x hx
  have HE (i:Fin 2):∀ᶠ n in atTop,|(alignedLocalizationRadius (s.K n) (s.β n))^2*(s.E n i-alignedThreshold (s.K n) (s.β n))-s.e₀|<1:=by
    exact (Metric.tendsto_nhds.mp (s.hE0 i)) 1 zero_lt_one
  have H:∀ᶠ n in atTop, _ := HS.and (HR.and (HF.and (HQ.and ((HE 0).and (HE 1)))))
  obtain ⟨N,hN⟩:=eventually_atTop.1 H
  refine ⟨N,max M 0+2,by positivity,?_,?_,?_,?_⟩
  · intro n x hx
    exact (hN _ (by omega)).1 x hx
  · intro n x hx
    have H':=hN (n+N) (by omega)
    have H1:=abs_lt.mp (H'.2.1 x hx)
    have H2:=abs_lt.mp (H'.2.2.1 x hx)
    change 1/2≤localizedWidth (s.K (n+N)) (s.β (n+N)) (s.hβ (n+N)) x
    rw [localized_width_eq_graphs]
    linarith
  · intro n i x hx
    have H':=hN (n+N) (by omega)
    have H1:=abs_lt.mp (H'.2.2.2.1 x hx)
    have H2:|(alignedLocalizationRadius (s.K (n+N)) (s.β (n+N)))^2*(s.E (n+N) i-alignedThreshold (s.K (n+N)) (s.β (n+N)))-s.e₀|<1:=by
      fin_cases i
      · exact H'.2.2.2.2.1
      · exact H'.2.2.2.2.2
    have H3:=abs_lt.mp H2
    have H4:|s.q x-s.e₀|≤max M 0:=(hM x hx).trans (le_max_left _ _)
    have H5:=abs_le.mp H4
    change |localizedPotential (s.K (n+N)) (s.β (n+N)) (s.hβ (n+N)) x-(alignedLocalizationRadius (s.K (n+N)) (s.β (n+N)))^2*(s.E (n+N) i-alignedThreshold (s.K (n+N)) (s.β (n+N)))|≤max M 0+2
    apply abs_le.mpr
    constructor <;> linarith [H1.1,H1.2,H3.1,H3.2,H5.1,H5.2]
  · intro x hx
    have H4:|s.q x-s.e₀|≤max M 0:=(hM x hx).trans (le_max_left _ _)
    linarith
#print axioms strip_tail_bounds
end RobinFull
