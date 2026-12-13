import ChaplyginBlowup.SeedTransverseMixedSoundGradient

/-! The two terms of the projected longitudinal input. One factor of
Mach comes from the background velocity Jacobian and one from the incoming
velocity. The incoming sound already has both factors of Mach. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic
local notation "Op" => (Space →L[ℝ] Space)

def transverseIncomingGeometry (J : SpaceTime → Op) (c : SpaceTime → ℝ)
    (U : SoundProfile) (e : SpaceTime × ℝ) : Space :=
  (J e.1-(J e.1).adjoint) (U e).fst -
    gradient (fun x => c (e.1.1,x)*(U ((e.1.1,x),e.2)).snd) e.1.2

theorem transverse_incoming_geometry_mixed {T R A B μ : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hμ : 0 ≤ μ) (t : Icc (0:ℝ) T)
    (i j : ℕ) (θ : ℝ) (J : SpaceTime → Op) (c : SpaceTime → ℝ) (U : SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let α := List.replicate j ((0,1):SpaceTime × ℝ)
    let vel (z : SpaceTime) := orderedDerivativeWithin Ω α (fun e => (U e).fst) (z,θ)
    let snd (z : SpaceTime) := orderedDerivativeWithin Ω α (fun e => (U e).snd) (z,θ)
    let ad : Op →L[ℝ] Op := (adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
    let skew := ContinuousLinearMap.id ℝ Op-ad
    let basis (p : Fin 3) := (ContinuousLinearMap.id ℝ ℝ).smulRight (axis p)
    let cost := (2:ℝ)^i*(‖ContinuousLinearMap.id ℝ Op‖*‖skew‖+
      8*R*‖lsmul ℝ ℝ (E := ℝ)‖*(∑ p : Fin 3, ‖basis p‖))*A*B
    ContDiffOn ℝ ∞ J S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ U Ω →
    (∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) J (t,x)) (A*μ) R ∧
      SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) c (t,x)) A R ∧
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) vel (t,x)) (B*μ) R ∧
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) snd (t,x)) (B*μ^2) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i) (fun z =>
      orderedDerivativeWithin Ω α (transverseIncomingGeometry J c U) (z,θ)) (t,x)) (cost*μ^2) (8*R) := by
  intro S Ω d α vel snd ad skew basis cost sJ sc sU raw
  let SJ := skew ∘ J
  let ev := ContinuousLinearMap.id ℝ Op
  let p := lsmul ℝ ℝ (E := ℝ)
  let v (e : SpaceTime × ℝ) := SJ e.1 (U e).fst
  let s (e : SpaceTime × ℝ) := (U e).snd
  let f (e : SpaceTime × ℝ) := c e.1*s e
  let g (e : SpaceTime × ℝ) := gradient (fun x => f ((e.1.1,x),e.2)) e.1.2
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho : UniqueDiffOn ℝ Ω := hs.prod uniqueDiffOn_univ
  have ssj : ContDiffOn ℝ ∞ SJ S := skew.contDiff.comp_contDiffOn sJ
  have sv : ContDiffOn ℝ ∞ v Ω := (ssj.comp contDiff_fst.contDiffOn (fun _ he => he.1)).clm_apply sU.fst
  have sg : ContDiffOn ℝ ∞ g Ω := profile_slice_gradient_contDiffOn hT
    ((sc.comp contDiff_fst.contDiffOn (fun _ he => he.1)).mul sU.snd)
  have slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : SpaceTime × ℝ → E}
      (sa : ContDiffOn ℝ ∞ a Ω) : ContDiffOn ℝ ∞ (fun z => orderedDerivativeWithin Ω α a (z,θ)) S :=
    (orderedDerivativeWithin_contDiffOn ho sa α).comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,mem_univ θ⟩)
  have coeff (k : ℕ) (hk : k ≤ i) : SpatialGevreySup
      (fun x => orderedDerivativeWithin S (d k) SJ (t,x)) (‖skew‖*(A*μ)) R := by
    have st : ContDiff ℝ ∞ (fun x : Space => orderedDerivativeWithin S (d k) J (t,x)) := contDiffOn_univ.mp
      ((orderedDerivativeWithin_contDiffOn hs sJ (d k)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨t.property,mem_univ x⟩))
    have eq := funext fun x : Space => orderedDerivativeWithin_map hs sJ skew (d k)
      (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
    rw [show (fun x => orderedDerivativeWithin S (d k) SJ (t,x)) =
      skew ∘ (fun x : Space => orderedDerivativeWithin S (d k) J (t,x)) from eq]
    exact (raw k hk).1.postcomp st skew
  have motion := bilinear_time_uniform_grade ev hT hR (mul_nonneg (norm_nonneg skew) (mul_nonneg hA hμ))
    (mul_nonneg hB hμ) i t SJ vel ssj (slice sU.fst) coeff (fun k hk => (raw k hk).2.2.1)
  have press := transverse_sound_product_mixed_grade hT hR hA (mul_nonneg hB (sq_nonneg μ)) i j θ t c s
    sc sU.snd (fun k hk => (raw k hk).2.1) (fun k hk => (raw k hk).2.2.2)
  let neg := -ContinuousLinearMap.id ℝ Space
  have rep : transverseIncomingGeometry J c U = v+(neg ∘ g) := by funext e; exact sub_eq_add_neg _ _
  have read : EqOn (fun z => orderedDerivativeWithin Ω α (transverseIncomingGeometry J c U) (z,θ))
      (fun z => SJ z (vel z)-orderedDerivativeWithin Ω α g (z,θ)) S := by
    intro z hz
    have he : (z,θ) ∈ Ω := ⟨hz,mem_univ θ⟩
    change orderedDerivativeWithin Ω α (transverseIncomingGeometry J c U) (z,θ) =
      SJ z (vel z) - orderedDerivativeWithin Ω α g (z,θ)
    rw [rep,orderedDerivativeWithin_add_eq ho sv (neg.contDiff.comp_contDiffOn sg) α he]
    change orderedDerivativeWithin Ω α v (z,θ) + orderedDerivativeWithin Ω α (neg ∘ g) (z,θ) = _
    rw [orderedDerivativeWithin_map ho sg neg α he]
    have mul := closedProfile_angleJet_multiplier hs ssj sU.fst j hz θ
    exact congrArg (fun y => y + neg (orderedDerivativeWithin Ω α g (z,θ))) mul
  have timeEq := funext fun x : Space => orderedDerivativeWithin_congr_eqOn read (d i)
    (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  rw [timeEq]
  have m8 := spatialGevreyL2_mono (by positivity : 0 ≤ (2:ℝ)^i*(‖ev‖*(‖skew‖*(A*μ))*(B*μ)))
    (by positivity : 0 ≤ 2*R) (le_refl _) (show 2*R ≤ 8*R by linarith only [hR]) motion
  rw [show 4*(2*R) = 8*R by ring] at press
  have total := closedWord_sub_spatial_grade hT t (d i) (fun z => SJ z (vel z))
    (fun z => orderedDerivativeWithin Ω α g (z,θ)) (ssj.clm_apply (slice sU.fst)) (slice sg) m8 press
  let vCost := (2:ℝ)^i*(‖ev‖*(‖skew‖*(A*μ))*(B*μ))
  let sCost := (8*R)*((2:ℝ)^i*(‖p‖*A*(B*μ^2)))
  have money : vCost+(∑ n : Fin 3, ‖basis n‖*sCost) = cost*μ^2 := by
    rw [← Finset.sum_mul]
    dsimp only [vCost,sCost,cost,p,ev]
    ring
  exact money ▸ total

end ChaplyginBlowup.Seed
