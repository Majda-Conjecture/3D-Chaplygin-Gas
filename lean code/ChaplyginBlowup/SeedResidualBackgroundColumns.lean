import ChaplyginBlowup.SeedScalarRemainderCoefficientGrades

/-! The linear term of the last retained profile uses the actual
background state and each column of its Cartesian differential.  Their
finite time orders have one common spatial Gevrey bound independent of
the Mach number and the spatial scale of the seed. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem PreparedFiniteSeedHistory.residual_background_columns (b : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ H D : ℝ, 0 < H ∧ 0 < D ∧ ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let J (z : SpaceTime) := fderiv ℝ (fun x => W (z.1,x)) z.2
    let C (h : Fin 3) (z : SpaceTime) := J z (axis h)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    (∀ h, ContDiffOn ℝ ∞ (C h) S) ∧ ∀ (t : Icc (0:ℝ) T) k, k ≤ b →
      SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) W (t,x)) H D ∧
      ∀ h, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) (C h) (t,x)) H D := by
  obtain ⟨H,D,hH,hD,give⟩ := PreparedFiniteSeedHistory.scalar_remainder_coefficients b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let G := max H (12*D*H)
  have dd : D ≤ 4*D := by linarith only [hD]
  refine ⟨G,4*D,hH.trans_le (le_max_left _ _),by positivity,?_⟩
  intro X τ μ hτ hμ unit N w φ m a P₂ V K hist T S W J C d
  have ht : 0 < T := div_pos hτ hμ
  have unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
  have estimates := (give hτ hμ unit hist).2.2
  obtain ⟨_,_,_,_,_,_,smooth,_⟩ := hist
  have sj : ContDiffOn ℝ ∞ J S := (spatialJacobian_time_jet ht W smooth).1
  let ev (h : Fin 3) := apply ℝ SoundState (axis h)
  have evbound (h : Fin 3) : ‖ev h‖ ≤ 1 :=
    (ev h).opNorm_le_bound zero_le_one (fun u => by
      simpa [ev,axis,PiLp.norm_single] using u.le_opNorm (axis h))
  refine ⟨fun h => (ev h).contDiff.comp_contDiffOn sj,?_⟩
  intro t k hk
  let F (x : Space) := orderedDerivativeWithin S (d k) W (t,x)
  have slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : SpaceTime → E}
      (reg : ContDiffOn ℝ ∞ u S) : ContDiff ℝ ∞ (fun x : Space => orderedDerivativeWithin S (d k) u (t,x)) :=
    contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn unique reg _).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
  have read {E F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : E →L[ℝ] F') (u : SpaceTime → E)
      (reg : ContDiffOn ℝ ∞ u S) :
      (fun x : Space => orderedDerivativeWithin S (d k) (L ∘ u) (t,x)) =
        L ∘ fun x : Space => orderedDerivativeWithin S (d k) u (t,x) :=
    funext fun x => orderedDerivativeWithin_map unique reg L (d k) (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  obtain ⟨v,c,_,_⟩ := estimates t k hk
  have v' := spatialGevreySup_mono (mul_nonneg hH.le hμ.le) hD.le
    (mul_le_of_le_one_right hH.le unit) (le_refl D) v
  have c' := spatialGevreySup_mono (mul_nonneg hH.le (pow_nonneg hμ.le _)) hD.le
    (mul_le_of_le_one_right hH.le (pow_le_one₀ hμ.le unit)) (le_refl D) c
  have joint : SpatialGevreySup F H D := by
    let pv := fst ℝ Space ℝ
    let pc := snd ℝ Space ℝ
    change SpatialGevreySup (fun x : Space => orderedDerivativeWithin S (d k) (pv ∘ W) (t,x)) H D at v'
    change SpatialGevreySup (fun x : Space => orderedDerivativeWithin S (d k) (pc ∘ W) (t,x)) H D at c'
    rw [read pv W smooth] at v'
    rw [read pc W smooth] at c'
    intro l x
    have a := v' l x
    have c₀ := c' l x
    rw [orderedDerivative_map isOpen_univ _ pv (slice smooth).contDiffOn (mem_univ x)] at a
    rw [orderedDerivative_map isOpen_univ _ pc (slice smooth).contDiffOn (mem_univ x)] at c₀
    exact max_le a c₀
  refine ⟨spatialGevreySup_mono hH.le hD.le (le_max_left _ _) dd joint,?_⟩
  intro h
  have jac := spatialJacobian_time_sup_grade ht hH.le hD.le k t W smooth joint
  change SpatialGevreySup (fun x : Space => orderedDerivativeWithin S (d k) (ev h ∘ J) (t,x)) G (4*D)
  rw [read (ev h) J sj]
  have pos : 0 ≤ 12*D*H := by positivity
  exact spatialGevreySup_mono (mul_nonneg (norm_nonneg _) pos) (by positivity)
    ((mul_le_of_le_one_left pos (evbound h)).trans (le_max_right _ _)) le_rfl (jac.postcomp (slice sj) (ev h))

end ChaplyginBlowup.Seed
