import ChaplyginBlowup.SeedTransverseIncomingGeometryMixed
import ChaplyginBlowup.SeedPhysicalProfileSliceRates
import ChaplyginBlowup.SeedPreparedSoundAllTime

/-! Mach size of the geometric terms in the cancelled input of any
incoming polarized profile. All background coefficients and their time
derivatives are obtained from the physical flow in the chosen history. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic
local notation "Op" => (Space →L[ℝ] Space)

theorem PreparedFiniteSeedHistory.incoming_geometry_from_profile_rates (b : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {X τ μ : ℝ}, 2 ≤ X → 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := w.v z.1 z.2
    let c (z : SpaceTime) := (w.ρ z.1 z.2)⁻¹
    ∀ (U : SoundProfile) (q : ℕ), ContDiffOn ℝ ∞ U Ω →
      let size (j : ℕ) (l : List (Fin 3)) := X^(q*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
      (∀ (t : I) i, i ≤ b → ∀ j l,
        ProfileMixedBounds (profileMixedJet T (fun e => (U e).fst) t i j l) (μ^(if i = 0 then 1 else 2 : ℕ)*size j l) ∧
        ProfileMixedBounds (profileMixedJet T (fun e => (U e).snd) t i j l) (μ^2*size j l)) →
      let Xq := X^q
      let R' := max D (4*Xq)
      let geo := transverseIncomingGeometry (velocityJacobian v) c U
      ∀ (t : I) i, i ≤ b → ∀ j θ,
        let α := List.replicate j ((0,1):SpaceTime × ℝ)
        let d := List.replicate i ((1,0):SpaceTime)
        let angleCost := Xq*(4*Xq)^j*(j.factorial:ℝ)^2
        SpatialGevreyL2 (fun x => orderedDerivativeWithin S d
          (fun z => orderedDerivativeWithin Ω α geo (z,θ)) (t,x))
          (C*(1+R')*angleCost*μ^2) (8*R') := by
  obtain ⟨Hv,Rv,hv,rv,velocity⟩ := PreparedFiniteSeedHistory.velocity_time_sup_grades b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨Hc,Rc,hc,rc,sound⟩ := PreparedFiniteSeedHistory.sound_coefficient_time_grades b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let D := max (4*Rv) Rc
  let A₀ := max (12*Rv*Hv) Hc
  let ev : Op →L[ℝ] Op := ContinuousLinearMap.id ℝ Op
  let ad : Op →L[ℝ] Op := (adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
  let skew : Op →L[ℝ] Op := ev-ad
  let g := ‖ev‖*‖skew‖
  let basis (p : Fin 3) := (ContinuousLinearMap.id ℝ ℝ).smulRight (axis p)
  let h := 8*‖lsmul ℝ ℝ (E := ℝ)‖*(∑ p : Fin 3, ‖basis p‖)
  let C := 1+(2:ℝ)^b*(g+h)*A₀
  have hD : 0 < D := rc.trans_le (le_max_right _ _)
  have hA : 0 ≤ A₀ := hc.le.trans (le_max_right _ _)
  have hg : 0 ≤ g := mul_nonneg ev.opNorm_nonneg skew.opNorm_nonneg
  have hh : 0 ≤ h := mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => (basis p).opNorm_nonneg)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,D,hC,hD,?_⟩
  intro X τ μ hX hτ hμ hu N w φ m a P₂ V K hist T I S Ω v c U q sU size input Xq R' geo t i hi j θ α d angleCost
  have hT : 0 < T := div_pos hτ hμ
  have x₀ := (zero_lt_two.trans_le hX).le
  have q₀ : 0 ≤ Xq := pow_nonneg x₀ _
  have hR' : 0 ≤ R' := hD.le.trans (le_max_left _ _)
  have ang₀ : 0 ≤ angleCost := by dsimp only [angleCost]; positivity
  have vGrades := velocity hτ hμ hu hist
  obtain ⟨_,_,cGrades⟩ := sound hτ hμ hu hist
  obtain ⟨_,_,_,_,_,_,sW,_⟩ := hist
  have sJ := (spatialJacobian_time_jet hT v sW.fst).1
  have weak (n : ℕ) : μ^(if n = 0 then 1 else 2 : ℕ) ≤ μ := by
    split
    · simp only [pow_one,le_refl]
    · simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left hu hμ.le
  have joint := transverse_incoming_geometry_mixed hT hR' hA ang₀ hμ.le t i j θ
    (velocityJacobian v) c U sJ sW.snd sU (by
      intro k hk
      have kb := hk.trans hi
      have vk := spatialGevreySup_mono (by positivity) rv.le (mul_le_mul_of_nonneg_left (weak k) hv.le) le_rfl
        (vGrades t k kb)
      have jk := spatialJacobian_time_sup_grade hT (mul_nonneg hv.le hμ.le) rv.le k t v sW.fst vk
      have ck := (cGrades t).2 k kb
      have cq : (μ^2)^(if k = 0 then 0 else 1 : ℕ) ≤ 1 :=
        pow_le_one₀ (sq_nonneg μ) (pow_le_one₀ hμ.le hu)
      have vu := (fixed_angle_profile_rates hT x₀ (pow_nonneg hμ.le _) t k j q sU.fst
        (fun l => (input t k kb j l).1) θ).1
      have su := (fixed_angle_profile_rates hT x₀ (sq_nonneg μ) t k j q sU.snd
        (fun l => (input t k kb j l).2) θ).1
      let e := μ^(if k = 0 then 1 else 2 : ℕ)
      have velCost : e*Xq*(4*Xq)^j*(j.factorial:ℝ)^2 ≤ angleCost*μ := calc
        _ = angleCost*e := by dsimp only [angleCost]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (weak k) ang₀
      refine ⟨spatialGevreySup_mono (by positivity) (by positivity)
        ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (le_max_left (12*Rv*Hv) Hc) hμ.le))
        ((le_max_left (4*Rv) Rc).trans (le_max_left D _)) jk,?_,
        spatialGevreyL2_mono (by positivity) (by positivity) velCost (le_max_right D _) vu,?_⟩
      · exact spatialGevreySup_mono (by positivity) rc.le
          ((mul_le_mul_of_nonneg_left cq hc.le).trans (by simpa only [mul_one] using le_max_right (12*Rv*Hv) Hc))
          ((le_max_right (4*Rv) Rc).trans (le_max_left D _)) ck.1
      · apply spatialGevreyL2_mono (by positivity) (by positivity) _ (le_max_right D _) su
        exact le_of_eq (by dsimp only [angleCost]; ring))
  have cost : g+8*R'*‖lsmul ℝ ℝ (E := ℝ)‖*(∑ p : Fin 3, ‖basis p‖) ≤ (g+h)*(1+R') := by
    rw [show 8*R'*‖lsmul ℝ ℝ (E := ℝ)‖*(∑ p : Fin 3, ‖basis p‖) = h*R' by dsimp only [h]; ring]
    nlinarith only [mul_nonneg hg hR',hh]
  have pos : 0 ≤ g+8*R'*‖lsmul ℝ ℝ (E := ℝ)‖*(∑ p : Fin 3, ‖basis p‖) :=
    add_nonneg hg (mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => (basis p).opNorm_nonneg))
  have lim : (2:ℝ)^b*(g+h)*A₀ ≤ C := le_add_of_nonneg_left zero_le_one
  apply spatialGevreyL2_mono (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) pos) hA) ang₀) (sq_nonneg μ))
    (by positivity) _ le_rfl joint
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg μ)
  apply mul_le_mul_of_nonneg_right _ ang₀
  calc
    _ ≤ ((2:ℝ)^b*((g+h)*(1+R')))*A₀ := mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_right₀ (by norm_num) hi) cost pos (by positivity)) hA
    _ = ((2:ℝ)^b*(g+h)*A₀)*(1+R') := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right lim (by positivity)

end ChaplyginBlowup.Seed
