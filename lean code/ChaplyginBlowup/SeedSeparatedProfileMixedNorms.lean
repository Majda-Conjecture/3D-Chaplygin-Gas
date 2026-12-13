import ChaplyginBlowup.SeedAngularEulerianTimeJet
import ChaplyginBlowup.SeedGevreySpatialSupProducts
import ChaplyginBlowup.SeedSecondVelocityJointBudget
import ChaplyginBlowup.SeedSpatialAngularCylinder

/-! Mixed derivatives of a separated profile on the closed time slab.
The fixed-angle estimates and the Lebesgue estimate over a full period
are obtained for the same physical derivative. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Angle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def profileMixedJet (T : ℝ) (U : SpaceTime × ℝ → E) (t : ℝ)
    (i j : ℕ) (l : List (Fin 3)) (y : Space × ℝ) : E :=
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  let d := List.replicate i (((1,0):SpaceTime), (0:ℝ))
  let α := List.replicate j ((0,1):SpaceTime × ℝ)
  orderedDerivative (l.map axis) (fun x => orderedDerivativeWithin Ω α (orderedDerivativeWithin Ω d U)
    ((t,x),y.2)) y.1

theorem profile_time_angle_exchange {T : ℝ} (hT : 0 < T) (i j : ℕ) {U : SpaceTime × ℝ → E} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d := ((1,0):SpaceTime)
    let α := List.replicate j ((0,1):SpaceTime × ℝ)
    ContDiffOn ℝ ∞ U Ω → ∀ z ∈ S, ∀ θ,
      orderedDerivativeWithin S (List.replicate i d) (fun q => orderedDerivativeWithin Ω α U (q,θ)) z =
      orderedDerivativeWithin Ω α (orderedDerivativeWithin Ω (List.replicate i (d,(0:ℝ))) U) (z,θ) := by
  intro S Ω d α su
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho : UniqueDiffOn ℝ Ω := hs.prod uniqueDiffOn_univ
  induction i with
  | zero => exact fun _ _ _ => rfl
  | succ i ih =>
    intro z hz θ
    let W := orderedDerivativeWithin Ω (List.replicate i (d,(0:ℝ))) U
    have sw : ContDiffOn ℝ ∞ W Ω := orderedDerivativeWithin_contDiffOn ho su _
    have step := angularJet_of_physical_timeDerivative hT j sw z hz θ
    have swapped := closedProfile_angleJet_eq_iteratedDeriv hs
      (orderedDerivativeWithin_contDiffOn ho sw [(d,(0:ℝ))]) j hz θ
    rw [List.replicate_succ,List.replicate_succ]
    change fderivWithin ℝ _ S z d = _
    rw [fderivWithin_congr' (fun q hq => ih q hq θ) hz]
    exact step.trans swapped.symm

theorem profileMixedJet_of_separated {T : ℝ} (hT : 0 < T) {U : SpaceTime × ℝ → E}
    {a : SpaceTime → E} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ U Ω → ContDiffOn ℝ ∞ a S →
    (∀ z ∈ S, ∀ θ, U (z,θ) = f θ • a z) →
    ∀ (t : Icc (0:ℝ) T) i j (l : List (Fin 3)) (y : Space × ℝ),
      profileMixedJet T U t i j l y = iteratedDeriv j f y.2 • orderedDerivative (l.map axis)
        (fun x => orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime)) a (t,x)) y.1 := by
  intro S Ω su sa rep t i j l y
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  let d := List.replicate i ((1,0):SpaceTime)
  let α := List.replicate j ((0,1):SpaceTime × ℝ)
  let L := iteratedDeriv j f y.2 • ContinuousLinearMap.id ℝ E
  have hθ : ContDiffAt ℝ j f y.2 := hf.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
  have eq : EqOn (fun z => orderedDerivativeWithin Ω α U (z,y.2)) (L ∘ a) S := by
    intro z hz
    apply (closedProfile_angleJet_eq_iteratedDeriv hs su j hz y.2).trans
    rw [funext (rep z hz)]
    exact iteratedDeriv_smul_const hθ (a z)
  let g (x : Space) := orderedDerivativeWithin S d a (t,x)
  have sg : ContDiff ℝ ∞ g := contDiffOn_univ.mp
    ((orderedDerivativeWithin_contDiffOn hs sa d).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  have slice : (fun x : Space => orderedDerivativeWithin S d
      (fun z => orderedDerivativeWithin Ω α U (z,y.2)) (t,x)) = L ∘ g := by
    funext x
    have here : (t.val,x) ∈ S := ⟨t.property,mem_univ x⟩
    exact (orderedDerivativeWithin_congr_eqOn eq d here).trans (orderedDerivativeWithin_map hs sa L d here)
  have swap : (fun x : Space => orderedDerivativeWithin Ω α
      (orderedDerivativeWithin Ω (List.replicate i (((1,0):SpaceTime),(0:ℝ))) U) ((t,x),y.2)) =
      (fun x : Space => orderedDerivativeWithin S d (fun z => orderedDerivativeWithin Ω α U (z,y.2)) (t,x)) :=
    funext fun x => (profile_time_angle_exchange hT i j su (t,x) ⟨t.property,mem_univ x⟩ y.2).symm
  exact (congrArg (fun q : Space → E => orderedDerivative (l.map axis) q y.1) (swap.trans slice)).trans
    (orderedDerivative_map isOpen_univ (l.map axis) L sg.contDiffOn (mem_univ y.1))

section Hilbert
variable {F : Type*} [NormedAddCommGroup F]

/-- Fixed-angle and full-period norms of one physical derivative. -/
def ProfileMixedBounds (J : Space × ℝ → F) (B : ℝ) : Prop :=
  let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) period))
  (∀ y, ‖J y‖ ≤ B) ∧ (∀ θ, MemLp (fun x => J (x,θ)) 2 volume ∧ lpNorm (fun x => J (x,θ)) 2 volume ≤ B) ∧
  MemLp J 2 ν ∧ lpNorm J 2 ν ≤ Real.sqrt period*B

theorem ProfileMixedBounds.mono {J : Space × ℝ → F} {B D : ℝ} (h : ProfileMixedBounds J B)
    (le : B ≤ D) : ProfileMixedBounds J D :=
  ⟨fun y => (h.1 y).trans le,fun θ => ⟨(h.2.1 θ).1,((h.2.1 θ).2).trans le⟩,
    h.2.2.1,h.2.2.2.trans (mul_le_mul_of_nonneg_left le (Real.sqrt_nonneg _))⟩

variable [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem separated_profile_mixed_norms {C A : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A) (p : ℕ) :
    ∃ k : ℕ, ∀ X ≥ 2, ∀ {T : ℝ}, 0 < T → ∀ {U : SpaceTime × ℝ → F}
      {a : SpaceTime → F} {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      (∀ j θ, |iteratedDeriv j f θ| ≤ A^(j+1)*(j.factorial:ℝ)^2*((angularWidth X)⁻¹)^j) →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let H := C*(X^1000)^p
      ContDiffOn ℝ ∞ U (S ×ˢ (univ : Set ℝ)) → ContDiffOn ℝ ∞ a S →
      (∀ z ∈ S, ∀ θ, U (z,θ) = f θ • a z) →
      ∀ (t : I) i {ε : ℝ}, 0 ≤ ε →
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime)) a (t,x)) (H*ε) H →
      ∀ j (l : List (Fin 3)),
        let J := profileMixedJet T U t i j l
        let B := ε*X^(k*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
        ProfileMixedBounds J B := by
  obtain ⟨D,hD,embed⟩ := exists_SpatialGevreySup_of_L2 (F := F)
  let K := (4+73*D)*C^3
  have c₀ := zero_le_one.trans hC
  have k₀ : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨k,pack⟩ := exists_secondVelocity_joint_budget k₀ (E := 1) le_rfl hA (τ := 0) le_rfl (p*3)
  refine ⟨k,?_⟩
  intro X hX T hT U a f hf ang I S H su sa rep t i ε hε rate j l J B
  let d := List.replicate i ((1,0):SpaceTime)
  let g (x : Space) := orderedDerivativeWithin S d a (t,x)
  let G := orderedDerivative (l.map axis) g
  let Aθ := iteratedDeriv j f
  let h := (4+73*D)*H^3
  let b := A^(j+1)*(j.factorial:ℝ)^2*((angularWidth X)⁻¹)^j
  let order := (h*ε)*h^l.length*(l.length.factorial:ℝ)^2
  have x₁ := one_le_two.trans hX
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (one_le_pow₀ x₁))
  have H₀ := zero_le_one.trans hH
  have h₀ : 0 ≤ h := by dsimp only [h]; positivity
  have ord₀ : 0 ≤ order := by dsimp only [order]; positivity
  have h2 : H ≤ H^2 := by simpa only [pow_one] using pow_le_pow_right₀ hH (by decide : 1 ≤ 2)
  have h3 : H ≤ H^3 := by simpa only [pow_one] using pow_le_pow_right₀ hH (by decide : 1 ≤ 3)
  have rad : 4*H ≤ h := mul_le_mul (le_add_of_nonneg_right (by positivity)) h3 H₀ (by positivity)
  have mag : H ≤ h := (le_mul_of_one_le_left H₀ (by norm_num : (1:ℝ) ≤ 4)).trans rad
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have sg : ContDiff ℝ ∞ g := contDiffOn_univ.mp
    ((orderedDerivativeWithin_contDiffOn hs sa d).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  have raw := embed (mul_nonneg H₀ hε) H₀ sg rate
  have poly : 1+8*H+(4*H)^2*4 ≤ 73*H^2 := by nlinarith only [h2,one_le_pow₀ hH (n := 2)]
  have high : D*(1+8*H+(4*H)^2*4)*(H*ε) ≤ h*ε := calc
    _ ≤ D*(73*H^2)*(H*ε) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left poly hD.le) (mul_nonneg H₀ hε)
    _ = (73*D)*H^3*ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4))
      (pow_nonneg H₀ 3)) hε
  have sup := spatialGevreySup_mono (by positivity) (by positivity) high rad raw
  have l2 := spatialGevreyL2_mono (mul_nonneg H₀ hε) H₀ (mul_le_mul_of_nonneg_right mag hε) mag rate
  have ph : K*(X^1000)^(p*3) = h := by dsimp only [K,h,H]; rw [pow_mul,mul_pow]; ring
  have pay : h*b*h^l.length*(l.length.factorial:ℝ)^2 ≤ X^(k*(l.length+j+1))*((l.length+j).factorial:ℝ)^2 := by
    have both := pack X hX l.length j
    simp only [zero_mul,add_zero,ph] at both
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) h₀) (pow_nonneg h₀ _)) (sq_nonneg _)).trans both
  have cost (θ : ℝ) : |Aθ θ| * order ≤ B := calc
    _ ≤ b*order := mul_le_mul_of_nonneg_right (ang j θ) ord₀
    _ = ε*(h*b*h^l.length*(l.length.factorial:ℝ)^2) := by dsimp only [order]; ring
    _ ≤ _ := by simpa only [B,mul_assoc] using mul_le_mul_of_nonneg_left pay hε
  have form (y) : J y = Aθ y.2 • G y.1 := profileMixedJet_of_separated hT hf su sa rep t i j l y
  have cg : Continuous G := (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ sg.contDiffOn)).continuous
  have ca : Continuous Aθ := hf.continuous_iteratedDeriv j (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
  have cj : Continuous J := ((ca.comp continuous_snd).smul (cg.comp continuous_fst)).congr (fun y => (form y).symm)
  have slice (θ : ℝ) : MemLp (fun x => J (x,θ)) 2 volume ∧ lpNorm (fun x => J (x,θ)) 2 volume ≤ B := by
    have sliceForm : (fun x => J (x,θ)) = Aθ θ • G := funext fun x => form (x,θ)
    rw [sliceForm]
    refine ⟨(l2 l).1.const_smul _,?_⟩
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (l2 l).2 (abs_nonneg _)).trans (cost θ)
  refine ⟨fun y => ?_,slice,periodCylinder_l2_of_spatial_slices cj period_pos.le (by dsimp only [B]; positivity) (fun θ _ => slice θ)⟩
  rw [form,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (sup l y.1) (abs_nonneg _)).trans (cost y.2)

end Hilbert
end ChaplyginBlowup.Seed
