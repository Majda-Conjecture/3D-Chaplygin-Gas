import ChaplyginBlowup.SeedPreparedLongitudinalProjectionMixed
import ChaplyginBlowup.SeedPreparedVelocityAllTimeSup
import ChaplyginBlowup.SeedClosedJacobianTimeGrades

/-! The velocity of the longitudinal remainder is the projection of
the raw velocity plus twice the physical velocity Jacobian applied to κ.
Only the raw and transverse fields carry angular derivatives. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic
local notation "Op" => (Space →L[ℝ] Space)

theorem PreparedFiniteSeedHistory.longitudinal_velocity_remainder_mixed (b : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hB : 0 ≤ B) (hR : 0 < R) (hP : 1 ≤ P)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ C D Hj Rj : ℝ, 0 < C ∧ 0 < D ∧ 0 < Hj ∧ 0 < Rj ∧
    ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let J := velocityJacobian (fun z : SpaceTime => w.v z.1 z.2)
    ∀ (κ : SpaceTime × ℝ → Space) (Rt Rl : SoundProfile),
      ContDiffOn ℝ ∞ κ Ω → ContDiffOn ℝ ∞ Rt Ω →
      (∀ e ∈ Ω, (Rl e).fst = phaseLongitudinal (m e.1) (Rt e).fst+
        (2:ℝ) • phaseLongitudinal (m e.1) (J e.1 (κ e))) →
      ∀ (t : Icc (0:ℝ) T) (j : ℕ) (θ : ℝ) {H Hκ Rf : ℝ}, 0 ≤ H → 0 ≤ Hκ → 0 ≤ Rf →
      let α := List.replicate j ((0,1):SpaceTime × ℝ)
      let time (i : ℕ) := List.replicate i ((1,0):SpaceTime)
      let read (i : ℕ) (U : SpaceTime × ℝ → Space) (x : Space) := orderedDerivativeWithin S (time i)
        (fun z => orderedDerivativeWithin Ω α U (z,θ)) (t,x)
      (∀ i ≤ b, SpatialGevreyL2 (read i (fun e => (Rt e).fst)) (H*μ^2) Rf) →
      (∀ i ≤ b, SpatialGevreyL2 (read i κ) (Hκ*μ) Rf) →
      ∀ i ≤ b, SpatialGevreyL2 (read i (fun e => (Rl e).fst))
        (C*(H+2*((2:ℝ)^b*‖ContinuousLinearMap.id ℝ Op‖*Hj*Hκ))*μ^2) (2*max D (2*max Rj Rf)) := by
  obtain ⟨C,D,hC,hD,project⟩ := PreparedFiniteSeedHistory.longitudinal_projection_mixed b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) hB hR hP hr hM hMt
  obtain ⟨Hv,Rv,hv,rv,velocity⟩ := PreparedFiniteSeedHistory.velocity_time_sup_grades b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let Hj := 12*Rv*Hv
  let Rj := 4*Rv
  have hj : 0 < Hj := by dsimp only [Hj]; positivity
  have rj : 0 < Rj := by dsimp only [Rj]; positivity
  refine ⟨C,D,Hj,Rj,hC,hD,hj,rj,?_⟩
  intro X τ μ hτ hμ hu N w φ m a P₂ V K hist T S Ω J κ Rt Rl sκ sRt formula t j θ H Hκ Rf hH hk hRf α time read raw trans i hi
  have hT : 0 < T := div_pos hτ hμ
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho : UniqueDiffOn ℝ Ω := hs.prod uniqueDiffOn_univ
  let rad := max Rj Rf
  have rad₀ : 0 ≤ rad := rj.le.trans (le_max_left _ _)
  let ev := ContinuousLinearMap.id ℝ Op
  let q := (2:ℝ)^b*‖ev‖*Hj*Hκ
  have q₀ : 0 ≤ q := by dsimp only [q]; positivity
  let F (e : SpaceTime × ℝ) := (Rt e).fst
  let G (e : SpaceTime × ℝ) := J e.1 (κ e)
  let U := F+(G+G)
  let sl (f : SpaceTime × ℝ → Space) (z : SpaceTime) := orderedDerivativeWithin Ω α f (z,θ)
  have jets := velocity hτ hμ hu hist
  have proj := project hτ hμ hu hist
  obtain ⟨_,_,_,_,_,_,sw,_⟩ := hist
  have sj : ContDiffOn ℝ ∞ J S := (spatialJacobian_time_jet hT _ sw.fst).1
  have sG : ContDiffOn ℝ ∞ G Ω := (sj.comp contDiff_fst.contDiffOn (fun _ he => he.1)).clm_apply sκ
  have sU : ContDiffOn ℝ ∞ U Ω := sRt.fst.add (sG.add sG)
  have smooth {f : SpaceTime × ℝ → Space} (sf : ContDiffOn ℝ ∞ f Ω) : ContDiffOn ℝ ∞ (sl f) S :=
    (orderedDerivativeWithin_contDiffOn ho sf α).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hz => ⟨hz,mem_univ θ⟩)
  have jbound (k : ℕ) (kb : k ≤ b) : SpatialGevreySup
      (fun x => orderedDerivativeWithin S (time k) J (t,x)) (Hj*μ) rad := by
    have decay : μ^(if k=0 then 1 else 2 : ℕ) ≤ μ := by
      split
      · simp
      · simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left hu hμ.le
    have v := spatialGevreySup_mono (by positivity) rv.le (mul_le_mul_of_nonneg_left decay hv.le) le_rfl (jets t k kb)
    have g := spatialJacobian_time_sup_grade hT (mul_nonneg hv.le hμ.le) rv.le k t _ sw.fst v
    exact spatialGevreySup_mono (by positivity) (by positivity) (mul_assoc _ _ _).symm.le (le_max_left _ _) g
  have gbound (l : ℕ) (hl : l ≤ b) : SpatialGevreyL2 (read l G) (q*μ^2) (2*rad) := by
    have prod := bilinear_time_uniform_grade ev hT rad₀ (mul_nonneg hj.le hμ.le) (mul_nonneg hk hμ.le)
      l t J (sl κ) sj (smooth sκ) (fun k kl => jbound k (kl.trans hl)) (fun k kl =>
        spatialGevreyL2_mono (mul_nonneg hk hμ.le) hRf le_rfl (le_max_right _ _) (trans k (kl.trans hl)))
    have aa : EqOn (sl G) (fun z => J z (sl κ z)) S := fun z hz =>
      closedProfile_angleJet_multiplier hs sj sκ j hz θ
    have word : read l G = fun x => orderedDerivativeWithin S (time l) (fun z => J z (sl κ z)) (t,x) :=
      funext fun x => orderedDerivativeWithin_congr_eqOn aa (time l) (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
    rw [word]
    have cost : (2:ℝ)^l*(‖ev‖*(Hj*μ)*(Hκ*μ)) ≤ q*μ^2 := calc
      _ ≤ (2:ℝ)^b*(‖ev‖*(Hj*μ)*(Hκ*μ)) := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hl) (by positivity)
      _ = _ := by dsimp only [q]; ring
    exact spatialGevreyL2_mono (by positivity) (by positivity) cost le_rfl prod
  have add (l : ℕ) {f g : SpaceTime × ℝ → Space} {p q' : ℝ} (sf : ContDiffOn ℝ ∞ f Ω)
      (sg : ContDiffOn ℝ ∞ g Ω) (gf : SpatialGevreyL2 (read l f) p (2*rad))
      (gg : SpatialGevreyL2 (read l g) q' (2*rad)) : SpatialGevreyL2 (read l (f+g)) (p+q') (2*rad) := by
    have split : EqOn (sl (f+g)) (fun z => sl f z+sl g z) S := fun z hz =>
      orderedDerivativeWithin_add_eq ho sf sg α (show (z,θ) ∈ Ω from ⟨hz,mem_univ θ⟩)
    have word : read l (f+g) = fun x => orderedDerivativeWithin S (time l) (fun z => sl f z+sl g z) (t,x) :=
      funext fun x => orderedDerivativeWithin_congr_eqOn split (time l) (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
    rw [word]
    exact closedWord_add_spatial_grade hT t (time l) (sl f) (sl g) (smooth sf) (smooth sg) gf gg
  have ub (l : ℕ) (hl : l ≤ b) : SpatialGevreyL2 (read l U) ((H+2*q)*μ^2) (2*rad) := by
    have f := spatialGevreyL2_mono (mul_nonneg hH (sq_nonneg μ)) hRf le_rfl
      (show Rf ≤ 2*rad from (le_max_right _ _).trans (by linarith only [rad₀])) (raw l hl)
    have g := gbound l hl
    rw [show (H+2*q)*μ^2 = H*μ^2+(q*μ^2+q*μ^2) by ring]
    exact add l sRt.fst (sG.add sG) f (add l sG sG g g)
  have est := (proj U sU).2 t j θ (show 0 ≤ (H+2*q)*μ^2 by positivity)
    (show 0 ≤ 2*rad by positivity) ub i hi
  have eq : EqOn (fun e => (Rl e).fst) (fun e => phaseLongitudinal (m e.1) (U e)) Ω := by
    intro e he
    change (Rl e).fst = phaseLongitudinal (m e.1) ((Rt e).fst+(J e.1 (κ e)+J e.1 (κ e)))
    rw [formula e he,map_add,map_add,two_smul]
  have feq : EqOn (sl (fun e => (Rl e).fst)) (sl (fun e => phaseLongitudinal (m e.1) (U e))) S :=
    fun z hz => orderedDerivativeWithin_congr_eqOn eq α (show (z,θ) ∈ Ω from ⟨hz,mem_univ θ⟩)
  have readEq : read i (fun e => (Rl e).fst) = read i (fun e => phaseLongitudinal (m e.1) (U e)) :=
    funext fun x => orderedDerivativeWithin_congr_eqOn feq (time i) (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  rw [readEq,mul_assoc C]
  exact est

end ChaplyginBlowup.Seed
