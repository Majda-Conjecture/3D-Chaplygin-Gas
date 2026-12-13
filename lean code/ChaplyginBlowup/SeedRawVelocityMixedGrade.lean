import ChaplyginBlowup.SeedRawVelocityFromCancelledInput
import ChaplyginBlowup.SeedIncomingMaterialMixedGrade
import ChaplyginBlowup.SeedTransverseIncomingGeometryMixed

/-! Closed-slab mixed estimate for the velocity component of the raw
remainder. The restored adjoint Jacobian multiplies the same incoming
velocity, so it also has two powers of Mach. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic
local notation "Op" => (Space →L[ℝ] Space)

theorem raw_velocity_mixed_from_cancelled {T R A B C μ : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hμ : 0 ≤ μ) (t : Icc (0:ℝ) T) (i j : ℕ) (θ : ℝ)
    (v : SpaceTime → Space) (U Rt : SoundProfile) (f : SpaceTime × ℝ → Space) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let J := velocityJacobian v
    let D (e : SpaceTime × ℝ) := ((fderivWithin ℝ U Ω e) ((1,v e.1),0)).fst
    let H (e : SpaceTime × ℝ) := (J e.1).adjoint (U e).fst
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let α := List.replicate j ((0,1):SpaceTime × ℝ)
    let sl (g : SpaceTime × ℝ → Space) (z : SpaceTime) := orderedDerivativeWithin Ω α g (z,θ)
    let read (g : SpaceTime × ℝ → Space) (x : Space) := orderedDerivativeWithin S (d i) (sl g) (t,x)
    let P (z : SpaceTime) := sl (fun e => (U e).fst) z
    let ad : Op →L[ℝ] Op := (adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
    let L := ∑ k : Fin 3, ‖(lsmul ℝ ℝ (E := Space)).comp (EuclideanSpace.proj k : Space →L[ℝ] ℝ)‖
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ U Ω → ContDiffOn ℝ ∞ Rt Ω →
    EqOn (fun e => (Rt e).fst) (fun e => f e+(D e+H e)) Ω →
    (∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) v (t,x)) (A*μ) R ∧
      SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) J (t,x)) (A*μ) R ∧
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) P (t,x)) (B*μ) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d (i+1)) P (t,x)) (B*μ^2) R →
    SpatialGevreyL2 (read f) (C*μ^2) (8*R) →
    SpatialGevreyL2 (read (fun e => (Rt e).fst))
      ((C+(B+(2:ℝ)^i*L*A*(4*R*B))+(2:ℝ)^i*‖ContinuousLinearMap.id ℝ Op‖*‖ad‖*A*B)*μ^2) (8*R) := by
  intro S Ω J D H d α sl read P ad L sv sU sRt eq input next gf
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho : UniqueDiffOn ℝ Ω := hs.prod uniqueDiffOn_univ
  let K := ad ∘ J
  have sj : ContDiffOn ℝ ∞ J S := (spatialJacobian_time_jet hT v sv).1
  have sk := ad.contDiff.comp_contDiffOn sj
  have lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : SpaceTime → E}
      (sa : ContDiffOn ℝ ∞ a S) : ContDiffOn ℝ ∞ (fun e : SpaceTime × ℝ => a e.1) Ω :=
    sa.comp contDiff_fst.contDiffOn (fun _ h => h.1)
  have slice {g : SpaceTime × ℝ → Space} (sg : ContDiffOn ℝ ∞ g Ω) : ContDiffOn ℝ ∞ (sl g) S :=
    (orderedDerivativeWithin_contDiffOn ho sg α).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ h => ⟨h,mem_univ θ⟩)
  have sH : ContDiffOn ℝ ∞ H Ω := (lift sk).clm_apply sU.fst
  have sD : ContDiffOn ℝ ∞ D Ω := ((sU.fderivWithin ho (m := ∞) (by simp)).clm_apply
    ((contDiffOn_const.prodMk (lift sv)).prodMk contDiffOn_const)).fst
  have sf : ContDiffOn ℝ ∞ f Ω := (sRt.fst.sub (sD.add sH)).congr (fun e he => by
    change f e = (Rt e).fst-(D e+H e)
    rw [show (Rt e).fst = f e+(D e+H e) from eq he,add_sub_cancel_right])
  have gD := incoming_material_mixed_grade hT hR hA hB hμ t i j θ v U sv sU
    (fun k hk => (input k hk).1) (fun k hk => (input k hk).2.2) next
  rw [show 2*(4*R) = 8*R by ring] at gD
  have bounds (k : ℕ) (hk : k ≤ i) : SpatialGevreySup
      (fun x => orderedDerivativeWithin S (d k) K (t,x)) (‖ad‖*(A*μ)) R := by
    have st : ContDiff ℝ ∞ (fun x : Space => orderedDerivativeWithin S (d k) J (t,x)) := contDiffOn_univ.mp
      ((orderedDerivativeWithin_contDiffOn hs sj (d k)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨t.property,mem_univ x⟩))
    have map := funext fun x : Space => orderedDerivativeWithin_map hs sj ad (d k)
      (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
    rw [show (fun x => orderedDerivativeWithin S (d k) K (t,x)) =
      ad ∘ (fun x => orderedDerivativeWithin S (d k) J (t,x)) from map]
    exact (input k hk).2.1.postcomp st ad
  let ev := ContinuousLinearMap.id ℝ Op
  have prod := bilinear_time_uniform_grade ev hT hR (mul_nonneg (norm_nonneg ad) (mul_nonneg hA hμ))
    (mul_nonneg hB hμ) i t K P sk (slice sU.fst) bounds (fun k hk => (input k hk).2.2)
  have he : EqOn (sl H) (fun z => K z (P z)) S := fun z hz =>
    closedProfile_angleJet_multiplier hs sk sU.fst j hz θ
  have gH : SpatialGevreyL2 (read H) ((2:ℝ)^i*(‖ev‖*(‖ad‖*(A*μ))*(B*μ))) (8*R) := by
    have move : read H = fun x => orderedDerivativeWithin S (d i) (fun z => K z (P z)) (t,x) :=
      funext fun x => orderedDerivativeWithin_congr_eqOn he (d i) (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
    rw [move]
    exact spatialGevreyL2_mono (by positivity) (by positivity : 0 ≤ 2*R) le_rfl (by linarith only [hR]) prod
  have add {g h : SpaceTime × ℝ → Space} {a b : ℝ} (sg : ContDiffOn ℝ ∞ g Ω) (sh : ContDiffOn ℝ ∞ h Ω)
      (gg : SpatialGevreyL2 (read g) a (8*R)) (gh : SpatialGevreyL2 (read h) b (8*R)) :
      SpatialGevreyL2 (read (g+h)) (a+b) (8*R) := by
    have q : EqOn (sl (g+h)) (fun z => sl g z+sl h z) S :=
      fun z hz => orderedDerivativeWithin_add_eq ho sg sh α (show (z,θ) ∈ Ω from ⟨hz,mem_univ θ⟩)
    rw [show read (g+h) = fun x => orderedDerivativeWithin S (d i) (fun z => sl g z+sl h z) (t,x) from
      funext fun x => orderedDerivativeWithin_congr_eqOn q (d i) (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)]
    exact closedWord_add_spatial_grade hT t (d i) (sl g) (sl h) (slice sg) (slice sh) gg gh
  have gD' : SpatialGevreyL2 (read D) ((B+(2:ℝ)^i*L*A*(4*R*B))*μ^2) (8*R) := gD
  have total := add sf (sD.add sH) gf (add sD sH gD' gH)
  have readEq : EqOn (sl (fun e => (Rt e).fst)) (sl (f+(D+H))) S := fun z hz =>
    orderedDerivativeWithin_congr_eqOn eq α (show (z,θ) ∈ Ω from ⟨hz,mem_univ θ⟩)
  rw [show read (fun e => (Rt e).fst) = read (f+(D+H)) from
    funext fun x => orderedDerivativeWithin_congr_eqOn readEq (d i) (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)]
  have amplitude : (C+(B+(2:ℝ)^i*L*A*(4*R*B))+(2:ℝ)^i*‖ContinuousLinearMap.id ℝ Op‖*‖ad‖*A*B)*μ^2 =
      C*μ^2+((B+(2:ℝ)^i*L*A*(4*R*B))*μ^2+(2:ℝ)^i*(‖ev‖*(‖ad‖*(A*μ))*(B*μ))) := by
    dsimp only [ev]
    ring
  rw [amplitude]
  exact total

end ChaplyginBlowup.Seed
