import ChaplyginBlowup.SeedSeparatedProfileMixedNorms
import ChaplyginBlowup.SeedClosedJacobianTimeGrades

/-! Read the derivative inputs of the mean equation from estimates of
the physical profile. All slice and component identities hold up to both
ends of the same closed interval. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem fixed_angle_profile_rates {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {T X ε : ℝ} (hT : 0 < T) (hX : 0 ≤ X) (hε : 0 ≤ ε)
    (t : Icc (0:ℝ) T) (i j k : ℕ) {U : SpaceTime × ℝ → F} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d := List.replicate i ((1,0):SpaceTime)
    let α := List.replicate j ((0,1):SpaceTime × ℝ)
    let R := X^k
    let A := ε*R*(4*R)^j*(j.factorial:ℝ)^2
    ContDiffOn ℝ ∞ U Ω →
    (∀ l : List (Fin 3), ProfileMixedBounds (profileMixedJet T U t i j l)
      (ε*(X^(k*(l.length+j+1))*((l.length+j).factorial:ℝ)^2))) →
    ∀ θ : ℝ,
      let g (x : Space) := orderedDerivativeWithin S d (fun z => orderedDerivativeWithin Ω α U (z,θ)) (t,x)
      SpatialGevreyL2 g A (4*R) ∧ SpatialGevreySup g A (4*R) := by
  intro S Ω d α R A su rates θ g
  have r₀ : 0 ≤ R := pow_nonneg hX _
  have cost (n : ℕ) : ε*(X^(k*(n+j+1))*((n+j).factorial:ℝ)^2) ≤ A*(4*R)^n*(n.factorial:ℝ)^2 := calc
    _ = (ε*R*R^n*R^j)*((n+j).factorial:ℝ)^2 := by rw [pow_mul,pow_succ,pow_add]; dsimp only [R]; ring
    _ ≤ (ε*R*R^n*R^j)*((4:ℝ)^n*(n.factorial:ℝ)^2*((4:ℝ)^j*(j.factorial:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (factorial_add_sq_le n j) (by positivity)
    _ = _ := by dsimp only [A]; rw [mul_pow,mul_pow]; ring
  have eq (l : List (Fin 3)) : (fun x => profileMixedJet T U t i j l (x,θ)) = orderedDerivative (l.map axis) g := by
    have slice : (fun x : Space => orderedDerivativeWithin Ω α
        (orderedDerivativeWithin Ω (List.replicate i (((1,0):SpaceTime),(0:ℝ))) U) ((t,x),θ)) = g :=
      funext fun x => (profile_time_angle_exchange hT i j su (t,x) ⟨t.property,mem_univ x⟩ θ).symm
    funext x
    exact congrArg (fun v => orderedDerivative (l.map axis) v x) slice
  constructor
  · intro l
    obtain ⟨mem,le⟩ := (rates l).2.1 θ
    rw [eq l] at mem le
    exact ⟨mem,le.trans (cost _)⟩
  · intro l x
    rw [← eq l]
    exact ((rates l).1 (x,θ)).trans (cost _)

theorem closed_profile_spatial_component_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} (hT : 0 < T)
    (π : E →L[ℝ] F) {U : SpaceTime × ℝ → E} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ U Ω → ∀ (t : Icc (0:ℝ) T) i θ (e : Space) (x : Space),
      let d := List.replicate i ((1,0):SpaceTime)
      orderedDerivativeWithin S d (fun z => π (fderivWithin ℝ U Ω (z,θ) ((0,e),0))) (t,x) =
      directional e (fun y => orderedDerivativeWithin S d (fun z => π (U (z,θ))) (t,y)) x := by
  intro S Ω su t i θ e x d
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  let u (z : SpaceTime) := π (U (z,θ))
  have s : ContDiffOn ℝ ∞ u S := π.contDiff.comp_contDiffOn
    (su.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,mem_univ _⟩))
  let J (z : SpaceTime) := fderiv ℝ (fun y => u (z.1,y)) z.2
  let ev := ContinuousLinearMap.apply ℝ F e
  have eq : EqOn (fun z => π (fderivWithin ℝ U Ω (z,θ) ((0,e),0))) (ev ∘ J) S := by
    intro z hz
    let loc (y : Space) := ((z.1,y),θ)
    have mloc : ∀ᶠ y : Space in nhds z.2, loc y ∈ Ω :=
      Filter.Eventually.of_forall fun _ => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩
    have atU := (su.differentiableOn (by simp) (z,θ) ⟨hz,mem_univ _⟩).hasFDerivWithinAt
    have embed := (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) θ z.2)
    have full := π.hasFDerivAt.comp z.2 (atU.comp_hasFDerivAt z.2 embed mloc)
    have jet : fderiv ℝ (fun y => u (z.1,y)) z.2 = _ := full.fderiv
    change _ = J z e
    dsimp only [J]
    rw [jet]
    simp
  obtain ⟨sm,comm⟩ := spatialJacobian_time_jet hT u s
  have here : (t.val,x) ∈ S := ⟨t.property,mem_univ x⟩
  exact (orderedDerivativeWithin_congr_eqOn eq d here).trans
    ((orderedDerivativeWithin_map hs sm ev d here).trans (congrArg (fun L : Space →L[ℝ] F => L e) (comm i here)))

theorem closed_profile_gradient_component_rate {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T B R : ℝ} (hT : 0 < T) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (π : E →L[ℝ] F) {U : SpaceTime × ℝ → E} (t : Icc (0:ℝ) T) (i : ℕ) (θ : ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d := List.replicate i ((1,0):SpaceTime)
    ContDiffOn ℝ ∞ U Ω →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S d (fun z => π (U (z,θ))) (t,x)) B R →
    ∀ b : Fin 3, SpatialGevreyL2 (fun x => orderedDerivativeWithin S d
      (fun z => π (fderivWithin ℝ U Ω (z,θ) ((0,axis b),0))) (t,x)) (4*R*B) (4*R) := by
  intro S Ω d su g b
  let u (z : SpaceTime) := π (U (z,θ))
  have s : ContDiffOn ℝ ∞ u S := π.contDiff.comp_contDiffOn
    (su.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,mem_univ _⟩))
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have sg : ContDiff ℝ ∞ (fun x : Space => orderedDerivativeWithin S d u (t,x)) := contDiffOn_univ.mp
    ((orderedDerivativeWithin_contDiffOn hs s d).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  have eq : (fun x => orderedDerivativeWithin S d (fun z => π (fderivWithin ℝ U Ω (z,θ) ((0,axis b),0))) (t,x)) =
      directional (axis b) (fun y => orderedDerivativeWithin S d u (t,y)) :=
    funext (closed_profile_spatial_component_time hT π su t i θ (axis b))
  rw [eq]
  exact SpatialGevreyL2.directional sg hB hR g b

theorem closed_profile_angle_component_time {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} (hT : 0 < T)
    (π : E →L[ℝ] F) {U : SpaceTime × ℝ → E} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ U Ω → ∀ i θ, EqOn
      (orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime)) (fun z => π (fderivWithin ℝ U Ω (z,θ) (0,1))))
      (orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime)) (fun z =>
        orderedDerivativeWithin Ω [(0,1)] (π ∘ U) (z,θ))) S := by
  intro S Ω su i θ
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  exact orderedDerivativeWithin_congr_eqOn (fun z hz =>
    (orderedDerivativeWithin_map (hs.prod uniqueDiffOn_univ) su π [(0,1)]
      (show (z,θ) ∈ Ω from ⟨hz,mem_univ _⟩)).symm) _

end ChaplyginBlowup.Seed
