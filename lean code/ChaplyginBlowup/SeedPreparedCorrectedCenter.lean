import ChaplyginBlowup.SeedFiniteCenterGradient
import ChaplyginBlowup.SeedCorrectionCenterSlowTime

/-! Read the centre of the same corrected velocity as the sum of the actual
finite ansatz and its physical Newton error, as at lines 5447–5460 and
5736–5746 of the supplement. -/
noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed
open Acoustic

set_option backward.isDefEq.respectTransparency false in
theorem PreparedFiniteSeedHistory.corrected_center
    {X τ μ speed A Q At Qt B R P r M Mt freq α radius bound : ℝ} {N : ℕ}
    {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
    {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K)
    (hX : 2 ≤ X) (hτ : 0 < τ) (hμ : 0 < μ) (hN : 1 ≤ N) (hf : 1 ≤ freq)
    (exactFlow : Flow) (ζ : Fin 3 → ℝ → Space → AcousticFibre) :
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Z (z : SpaceTime) : SoundState := (exactFlow.v z.1 z.2,(exactFlow.ρ z.1 z.2)⁻¹)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z + ∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let δ (z : SpaceTime) := soundFibreEquiv (Z z-U z)
    let C (s : ℝ) := μ⁻¹ • fderiv ℝ (fun x => (δ (s/μ,x)).snd) 0
    let C₁ (s : ℝ) := (μ⁻¹)^2 • fderiv ℝ (fun x => (ζ 1 (s/μ) x).snd) 0
    ContDiffOn ℝ ∞ Z S → (∀ t ∈ I, ∀ x, ζ 0 t x = δ (t,x)) →
    (∀ t x, HasDerivAt (fun t' => ζ 0 t' x) (ζ 1 t x) t) →
    (∀ (i : Fin 2) (j : Fin 3) t, t ∈ I → conjugatingWeight α radius 0 *
      ‖orderedDerivative [axis j] (ζ i.castSucc t) 0‖ ≤ bound) →
    ∀ s ∈ Icc 0 τ,
      let t := s/μ
      let n := innerSL ℝ (m (t,0))
      let G := (ContinuousLinearMap.id ℝ Space).prod (freq • n)
      let d (j : ℕ) := fderiv ℝ (fun y : Space × ℝ => (V j ((t,y.1),y.2)).fst) (0,0)
      let E := ∑ j ∈ Finset.Icc 2 N, (freq⁻¹)^j • (d j).comp G
      μ⁻¹ • fderiv ℝ (exactFlow.v t) 0 =
        μ⁻¹ • fderiv ℝ (w.v t) 0 + (μ⁻¹*(angularWidth X)⁻¹) • n.smulRight (a (t,0)) +
          (μ⁻¹ • E+C s) ∧
      ‖μ⁻¹ • E+C s‖ ≤ μ⁻¹*(freq⁻¹*(1+‖m (t,0)‖)*∑ j ∈ Finset.Icc 2 N, ‖d j‖)+μ⁻¹*(3*bound) ∧
      HasDerivWithinAt C (C₁ s) (Icc 0 τ) s ∧ ‖C₁ s‖ ≤ (μ⁻¹)^2*(3*bound) := by
  intro T I S Z W U δ C C₁ smoothZ agree time jets
  have hT : 0 < T := div_pos hτ hμ
  have finiteAt := data.center_gradient (freq := freq) hX hN hf
  obtain ⟨_,_,_,_,_,_,smoothW,smoothφ,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,profiles,_⟩ := data
  have graph : ContDiffOn ℝ ∞ (phaseGraph freq φ) S := contDiffOn_id.prodMk (smoothφ.const_smul freq)
  have smU : ContDiffOn ℝ ∞ U S := smoothW.add (ContDiffOn.sum (fun j hj =>
    ((profiles j hj).1.comp graph (fun z hz => ⟨hz,mem_univ _⟩)).const_smul ((freq⁻¹)^j)))
  have smδ : ContDiffOn ℝ ∞ δ S := soundFibreEquiv.contDiff.comp_contDiffOn (smoothZ.sub smU)
  have cs := correction_center_slow_time hT hμ δ ζ smδ (fun t ht x => (agree t ht x).symm) time jets
  have slab : μ*T = τ := by dsimp only [T]; field_simp
  intro s hs t n G d E
  have st : s ∈ Icc 0 (μ*T) := by rwa [slab]
  have ht : t ∈ I := ⟨div_nonneg hs.1 hμ.le,div_le_div_of_nonneg_right hs.2 hμ.le⟩
  obtain ⟨finite,error⟩ := finiteAt t ht
  obtain ⟨derivative,der0,der1⟩ := cs s st
  have slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : SpaceTime → F}
      (h : ContDiffOn ℝ ∞ u S) : DifferentiableAt ℝ (fun x => u (t,x)) 0 :=
    (contDiffOn_univ.mp (h.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨ht,mem_univ x⟩))).differentiable (by simp) _
  have split : exactFlow.v t = (fun x => (U (t,x)).fst) + (fun x => (δ (t,x)).snd) := by
    funext x
    change exactFlow.v t x = (U (t,x)).fst+(exactFlow.v t x-(U (t,x)).fst)
    abel
  have grad := (slice smU.fst).hasFDerivAt.add
    (slice ((WithLp.sndL 2 ℝ ℝ Space).contDiff.comp_contDiffOn smδ)).hasFDerivAt
  have realGrad : fderiv ℝ (exactFlow.v t) 0 = fderiv ℝ (fun x => (U (t,x)).fst) 0+
      fderiv ℝ (fun x => (δ (t,x)).snd) 0 := by rw [split]; exact grad.fderiv
  refine ⟨?_,?_,?_,der1⟩
  · rw [realGrad,finite]
    simp only [smul_add,smul_smul,add_assoc,C,E,G,d,n,t]
  · apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hμ).le]
    exact add_le_add (mul_le_mul_of_nonneg_left error (inv_pos.mpr hμ).le) der0
  · simpa only [slab] using derivative

end ChaplyginBlowup.Seed
