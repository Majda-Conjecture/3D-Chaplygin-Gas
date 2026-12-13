import ChaplyginBlowup.SeedPreparedSoundAllTime
import ChaplyginBlowup.SeedPreparedTransverseProjectionMixed
import ChaplyginBlowup.SeedPhysicalVelocityDivergenceMixed

/-! The coefficients of the sound remainder come from the very same
background. A positive time derivative of the sound speed, its spatial
differential, or the velocity divergence gains at least one Mach power. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem profile_coefficient_mixed_time_grade {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (P : E →L[ℝ] F →L[ℝ] G)
    {T R A B μ : ℝ} (hT : 0 < T) (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hμ : 0 ≤ μ) (hu : μ ≤ 1) (a b i j : ℕ) (t : Icc (0:ℝ) T) (θ : ℝ)
    (c : SpaceTime → E) (U : SpaceTime × ℝ → F) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let α := List.replicate j ((0,1):SpaceTime × ℝ)
    let u (z : SpaceTime) := orderedDerivativeWithin Ω α U (z,θ)
    let e (k : ℕ) : ℕ := if k=0 then 0 else 1
    ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ U Ω →
    (∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) c (t,x)) (A*μ^(a+e k)) R) →
    (∀ k ≤ i, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) u (t,x)) (B*μ^(b+e k)) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i)
      (fun z => orderedDerivativeWithin Ω α (fun y => P (c y.1) (U y)) (z,θ)) (t,x))
      ((2:ℝ)^i*(‖P‖*A*B)*μ^(a+b+e i)) (2*R) := by
  intro S Ω d α u e sc sU cc fields
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have su : ContDiffOn ℝ ∞ u S := (orderedDerivativeWithin_contDiffOn (hs.prod uniqueDiffOn_univ) sU α).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,mem_univ θ⟩)
  have angle : EqOn (fun z => orderedDerivativeWithin Ω α (fun y => P (c y.1) (U y)) (z,θ))
      (fun z => P (c z) (u z)) S := fun z hz => closedProfile_angleJet_multiplier hs
        (P.contDiff.comp_contDiffOn sc) sU j hz θ
  have word := funext fun x : Space => orderedDerivativeWithin_congr_eqOn angle (d i)
    (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  rw [word]
  exact bilinear_separated_time_grades P hT hR hA hB hμ hu a b i t c u sc su cc fields

theorem PreparedFiniteSeedHistory.scalar_remainder_coefficients (b : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ H D : ℝ, 0 < H ∧ 0 < D ∧ ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let v (z : SpaceTime) := w.v z.1 z.2
    let c (z : SpaceTime) := (w.ρ z.1 z.2)⁻¹
    let J (z : SpaceTime) := fderiv ℝ (fun x => c (z.1,x)) z.2
    let d (i : ℕ) := List.replicate i ((1,0):SpaceTime)
    let e (i : ℕ) : ℕ := if i=0 then 0 else 1
    ContDiffOn ℝ ∞ J S ∧ ContDiffOn ℝ ∞ (spatialDivergence v) S ∧
    ∀ (t : Icc (0:ℝ) T) i, i ≤ b →
      SpatialGevreySup (fun x => orderedDerivativeWithin S (d i) v (t,x)) (H*μ) D ∧
      SpatialGevreySup (fun x => orderedDerivativeWithin S (d i) c (t,x)) (H*μ^(e i)) D ∧
      SpatialGevreySup (fun x => orderedDerivativeWithin S (d i) J (t,x)) (H*μ^(e i)) D ∧
      SpatialGevreySup (fun x => orderedDerivativeWithin S (d i) (spatialDivergence v) (t,x)) (H*μ^(e i)) D := by
  obtain ⟨C,Rc,hc,rc,sound⟩ := PreparedFiniteSeedHistory.sound_coefficient_time_grades b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨V₀,Rv,hv,rv,velocity⟩ := PreparedFiniteSeedHistory.velocity_time_sup_grades b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let tr := VectorPotential.coordinateTrace
  let Hv := ‖tr‖*(12*Rv*V₀)
  let H := max V₀ (max C (max (12*Rc*C) Hv))
  let D := max (4*Rc) (4*Rv)
  have hd : 0 < D := (show 0 < 4*Rc by positivity).trans_le (le_max_left _ _)
  refine ⟨H,D,hv.trans_le (le_max_left _ _),hd,?_⟩
  intro X τ μ hτ hμ hu N w φ m a P₂ V K hist T S v c J d e
  have cgrade := (sound hτ hμ hu hist).2.2
  have vgrade := velocity hτ hμ hu hist
  obtain ⟨_,_,_,_,_,_,sw,_⟩ := hist
  have hT : 0 < T := div_pos hτ hμ
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have sj := (spatialJacobian_time_jet hT c sw.snd).1
  have svj := (spatialJacobian_time_jet hT v sw.fst).1
  have rep : spatialDivergence v = tr ∘ velocityJacobian v := by
    funext z
    simp only [tr,Function.comp_apply,VectorPotential.coordinateTrace,_root_.sum_apply,comp_apply,apply_apply,
      spatialDivergence,VectorPotential.divergence_eq_coordinate_sum]
    rfl
  refine ⟨sj,rep.symm ▸ tr.contDiff.comp_contDiffOn svj,?_⟩
  intro t i hi
  have em : μ ≤ μ^(e i) := by
    dsimp only [e]
    split
    · simpa only [pow_zero] using hu
    · simp
  have vw : μ^(if i=0 then 1 else 2 : ℕ) ≤ μ := by
    split
    · simp
    · simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left hu hμ.le
  have cw := pow_le_pow_left₀ (sq_nonneg μ)
    (by simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left hu hμ.le : μ^2 ≤ μ) (e i)
  have vc := spatialGevreySup_mono (by positivity) rv.le (mul_le_mul_of_nonneg_left vw hv.le) le_rfl (vgrade t i hi)
  have cc := spatialGevreySup_mono (by positivity) rc.le (mul_le_mul_of_nonneg_left cw hc.le) le_rfl (((cgrade t).2 i hi).1)
  have dc := spatialJacobian_time_sup_grade hT (mul_nonneg hc.le (pow_nonneg hμ.le _)) rc.le i t c sw.snd cc
  have dv := spatialJacobian_time_sup_grade hT (mul_nonneg hv.le hμ.le) rv.le i t v sw.fst vc
  have smooth : ContDiff ℝ ∞ (fun x : Space => orderedDerivativeWithin S (d i) (velocityJacobian v) (t,x)) :=
    contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hs svj (d i)).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
  have cvR : Rv ≤ D := (show Rv ≤ 4*Rv by linarith only [rv]).trans (le_max_right _ _)
  have ccR : Rc ≤ D := (show Rc ≤ 4*Rc by linarith only [rc]).trans (le_max_left _ _)
  have ch : C ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have jh : 12*Rc*C ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have dh : Hv ≤ H := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨spatialGevreySup_mono (by positivity) rv.le (mul_le_mul_of_nonneg_right (le_max_left _ _) hμ.le) cvR vc,
    spatialGevreySup_mono (by positivity) rc.le (mul_le_mul_of_nonneg_right ch (pow_nonneg hμ.le _)) ccR cc,
    spatialGevreySup_mono (by positivity) (by positivity) ((mul_assoc _ _ _).symm.le.trans
      (mul_le_mul_of_nonneg_right jh (pow_nonneg hμ.le _))) (le_max_left _ _) dc,?_⟩
  rw [rep]
  have word : (fun x : Space => orderedDerivativeWithin S (d i) (tr ∘ velocityJacobian v) (t,x)) =
      fun x => tr (orderedDerivativeWithin S (d i) (velocityJacobian v) (t,x)) :=
    funext fun x => orderedDerivativeWithin_map hs svj tr (d i) (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  rw [word]
  have cost : ‖tr‖*(12*Rv*(V₀*μ)) ≤ H*μ^(e i) := calc
    _ = Hv*μ := by dsimp only [Hv]; ring
    _ ≤ H*μ^(e i) := mul_le_mul dh em hμ.le (hv.le.trans (le_max_left _ _))
  exact spatialGevreySup_mono (by positivity) (by positivity) cost (le_max_right _ _) (dv.postcomp smooth tr)

end ChaplyginBlowup.Seed
