import ChaplyginBlowup.AcousticPhysicalSlab
import ChaplyginBlowup.SymmetricSlabSamePhysicalCoefficients

/-! The coefficient package of the original energy solver and the finite
construction have the same generators on the physical time interval. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff NNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 7000000 in
theorem physicalAcousticSlab_matches_coefficients
    {T : ℝ} (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
    (hc : ∀ t, ContDiff ℝ 1 (c t)) (hv : ∀ t, ContDiff ℝ 1 (v t))
    {C V Kc Kv : ℝ≥0}
    (hC : ∀ t x, |c t x| ≤ C) (hV : ∀ t x, ‖v t x‖ ≤ V)
    (hKc : ∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) (hKv : ∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kv)
    {Lc Lv Ldc Ldv : ℝ≥0}
    (hLc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s)
    (hLv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s)
    (hLdc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s)
    (hLdv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s)
    (S : SymmetricSlabCoefficients T AcousticFibre)
    (hPr : ∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
      S.principal t i y = acousticPrincipal (axis i) (c t y) (v t y))
    (hLo : ∀ (t : Icc (0:ℝ) T) (q : EnergySpace), (S.lower t q : Space → AcousticFibre) =ᵐ[volume]
      fun y => acousticLower (divergence (v t) y) (gradient (c t) y) (fderiv ℝ (v t) y) (q y)) :
    let S₀ := physicalAcousticSlab (T := T) c v hc hv hC hV hKc hKv hLc hLv hLdc hLdv
    (∀ t ∈ Icc 0 T, ∀ i, S₀.principal t i = S.principal t i) ∧
      ∀ t ∈ Icc 0 T, S₀.lower t = S.lower t := by
  intro S₀
  refine ⟨?_,?_⟩
  · intro t ht i
    funext y
    exact (hPr ⟨t,ht⟩ i y).symm
  · intro t ht
    apply ContinuousLinearMap.ext
    intro q
    apply Lp.ext
    have hRep : (S₀.lower t q : Space → AcousticFibre) =ᵐ[volume]
        fun y => acousticLower (divergence (v t) y) (gradient (c t) y) (fderiv ℝ (v t) y) (q y) :=
      spatialCoefficientL2_ae (acousticPhysicalLowerMemLp (hc t) (hv t) (hKc t) (hKv t)) q
    exact hRep.trans (hLo ⟨t,ht⟩ q).symm

end ChaplyginBlowup.Acoustic
