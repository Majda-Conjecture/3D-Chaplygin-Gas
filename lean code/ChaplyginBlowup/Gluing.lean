import ChaplyginBlowup.MaximalTime

/-! Glue two solutions across a sphere when they agree on an open annulus around it.
The agreement on the annulus is the hypothesis supplied by finite propagation from the initial data. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace ChaplyginBlowup.Gluing

def join (u w : Flow) (r : ℝ) : Flow where
  v t x := if ‖x‖ < r then u.v t x else w.v t x
  ρ t x := if ‖x‖ < r then u.ρ t x else w.ρ t x

private theorem spacetime_agreement {E : Type*} {f g : ℝ → Space → E} {T t : ℝ} {x : Space}
    (h : ∀ᶠ y in 𝓝 x, ∀ a ∈ Ico 0 T, f a y = g a y) :
    Function.uncurry f =ᶠ[𝓝[Ico 0 T ×ˢ (univ : Set Space)] (t,x)] Function.uncurry g := by
  have hy : ∀ᶠ p : ℝ × Space in 𝓝 (t,x), ∀ a ∈ Ico 0 T, f a p.2 = g a p.2 :=
    (continuous_snd.tendsto (t,x)) h
  filter_upwards [hy.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p hp ht
  exact hp p.1 ht.1

private theorem solves_of_local_agreement {v : Flow} {T : ℝ}
    (h : ∀ x : Space, ∃ w : Flow, SolvesOn w T ∧
      ∀ᶠ y in 𝓝 x, ∀ t ∈ Ico 0 T, v.v t y = w.v t y ∧ v.ρ t y = w.ρ t y) : SolvesOn v T := by
  obtain ⟨w₀, hw₀, _⟩ := h 0
  have point (t : ℝ) (ht : t ∈ Ico 0 T) (x : Space) :
      0 < v.ρ t x ∧
      derivWithin (fun a => v.ρ a x) (Ici 0) t + divergence (fun y => v.ρ t y • v.v t y) x = 0 ∧
      derivWithin (fun a => v.v a x) (Ici 0) t + fderiv ℝ (v.v t) x (v.v t x) +
        ((v.ρ t x)⁻¹ ^ 3) • gradient (v.ρ t) x = 0 := by
    obtain ⟨w,hw,hnear⟩ := h x
    have hx := hnear.self_of_nhds
    have hv : v.v t =ᶠ[𝓝 x] w.v t := hnear.mono (fun y hy => (hy t ht).1)
    have hd : v.ρ t =ᶠ[𝓝 x] w.ρ t := hnear.mono (fun y hy => (hy t ht).2)
    have hne : ∀ᶠ a in 𝓝[Ici 0] t, a ∈ Ico 0 T := by
      have hi : Iio T ∈ 𝓝 t := isOpen_Iio.mem_nhds ht.2
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hi] with a ha ha'
      exact ⟨ha, ha'⟩
    have hvTime : (fun a => v.v a x) =ᶠ[𝓝[Ici 0] t] (fun a => w.v a x) :=
      hne.mono (fun a ha => (hx a ha).1)
    have hdTime : (fun a => v.ρ a x) =ᶠ[𝓝[Ici 0] t] (fun a => w.ρ a x) :=
      hne.mono (fun a ha => (hx a ha).2)
    obtain ⟨hval, hrho⟩ := hx t ht
    have hmass : divergence (fun y => v.ρ t y • v.v t y) x =
        divergence (fun y => w.ρ t y • w.v t y) x := by
      unfold divergence
      rw [(hd.smul hv).fderiv_eq]
    rw [hval, hrho, hdTime.derivWithin_eq hrho, hvTime.derivWithin_eq hval,
      hmass, hv.fderiv_eq, hd.gradient_eq]
    exact ⟨hw.positiveRho t ht x, hw.mass t ht x, hw.momentum t ht x⟩
  refine ⟨hw₀.positiveTime, ?_, ?_, fun t ht x => (point t ht x).1,
    fun t ht x => (point t ht x).2.1, fun t ht x => (point t ht x).2.2⟩
  · intro p hp
    obtain ⟨w,hw,hn⟩ := h p.2
    exact (hw.smoothV p hp).congr_of_eventuallyEq_of_mem
      (spacetime_agreement (hn.mono (fun _ hy t ht => (hy t ht).1))) hp
  · intro p hp
    obtain ⟨w,hw,hn⟩ := h p.2
    exact (hw.smoothRho p hp).congr_of_eventuallyEq_of_mem
      (spacetime_agreement (hn.mono (fun _ hy t ht => (hy t ht).2))) hp

/-- The inner and outer solutions satisfy the continuity and momentum equations and agree pointwise on an open annulus of width 2δ. -/
theorem solves_join {u w : Flow} {T r δ : ℝ} (hu : SolvesOn u T) (hw : SolvesOn w T)
    (hδ : 0 < δ) (ha : ∀ t ∈ Ico 0 T, ∀ y : Space, |‖y‖-r| < δ →
      u.v t y = w.v t y ∧ u.ρ t y = w.ρ t y) : SolvesOn (join u w r) T := by
  apply solves_of_local_agreement
  intro x
  by_cases hx : ‖x‖ < r
  · refine ⟨u, hu, ?_⟩
    have hn : ∀ᶠ y in 𝓝 x, ‖y‖ < r := continuous_norm.continuousAt.eventually_lt continuousAt_const hx
    filter_upwards [hn] with y hy
    simp [join, hy]
  · refine ⟨w, hw, ?_⟩
    have hl : r-δ < ‖x‖ := by linarith [le_of_not_gt hx]
    have hn : ∀ᶠ y in 𝓝 x, r-δ < ‖y‖ := continuousAt_const.eventually_lt continuous_norm.continuousAt hl
    filter_upwards [hn] with y hy
    intro t ht
    by_cases hi : ‖y‖ < r
    · have hband : |‖y‖-r| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      simpa [join, hi] using ha t ht y hband
    · simp [join, hi]

theorem join_originBlowup {u w : Flow} {r T : ℝ} (hr : 0 < r) (h : OriginBlowup u T) :
    OriginBlowup (join u w r) T := by
  have hnear : ∀ᶠ y in 𝓝 (0 : Space), ‖y‖ < r :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hr)
  have he (s : ℝ) : (join u w r).v s =ᶠ[𝓝 0] u.v s :=
    hnear.mono (fun y hy => by simp [join, hy])
  intro K hK a ha
  obtain ⟨t,ht,hl⟩ := h K hK a ha
  exact ⟨t, ht, by simpa only [curl, (he t).fderiv_eq] using hl⟩

theorem maximal_join {u w : Flow} {T r δ : ℝ} (hu : SolvesOn u T) (hw : SolvesOn w T)
    (hr : 0 < r) (hδ : 0 < δ) (ha : ∀ t ∈ Ico 0 T, ∀ y : Space, |‖y‖-r| < δ →
      u.v t y = w.v t y ∧ u.ρ t y = w.ρ t y) (hω : OriginBlowup u T) :
    MaximalFrom (join u w r) (join u w r).trace T :=
  maximalFrom_of_originBlowup rfl (solves_join hu hw hδ ha) (join_originBlowup hr hω)

end ChaplyginBlowup.Gluing
