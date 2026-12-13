import ChaplyginBlowup.SeedScalarMixedMeanReadout
import ChaplyginBlowup.SeedMeanScalarPhysicalWordRates

/-! Complete the acoustic scalar of one finite step in the paper's order
of physical derivatives. The sole weaker L² estimate is for the value. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem completed_sound_mixed_norms {C : ℝ} (hc : 0 ≤ C) (k q : ℕ) :
    ∃ r : ℕ, ∀ X ≥ 2, ∀ {T μ : ℝ}, 0 < T → 0 ≤ μ → μ ≤ 1 → ∀ b : ℕ,
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let Ω := S ×ˢ (univ : Set ℝ)
      let H := C*X^k
      let price (s j : ℕ) (l : List (Fin 3)) := X^(s*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
      ∀ (L : SpaceTime → SoundState) (V P : SpaceTime × ℝ → ℝ),
      ContDiffOn ℝ ∞ L S → ContDiffOn ℝ ∞ V Ω → ContDiffOn ℝ ∞ P Ω →
      (∀ z ∈ S, ∀ θ, V (z,θ) = (L z).snd+P (z,θ)) →
      (∀ (t : I) i, i ≤ b → SpatialGevreyL2 (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ L) i (t,x))
        (H*μ^(if i = 0 then 1 else 2 : ℕ)) H) →
      (∀ t : I, SpatialGevreySup (fun x => (L (t,x)).snd) (H*μ^2) H ∧
        SpatialGevreyL2 (gradient (fun x => (L (t,x)).snd)) (H*μ^2) H) →
      (∀ (t : I) i, i ≤ b → ∀ j l, ProfileMixedBounds (profileMixedJet T P t i j l) (μ^2*price q j l)) →
      ∀ (t : I) i, i ≤ b → ∀ j l,
        (∀ y, ‖profileMixedJet T V t i j l y‖ ≤ μ^2*price r j l) ∧
        ProfileMixedBounds (profileMixedJet T V t i j l) (μ^(if i+j+l.length = 0 then 1 else 2 : ℕ)*price r j l) := by
  obtain ⟨E,hE,word⟩ := mean_scalar_physical_word_rates
  obtain ⟨r,pack⟩ := exists_seed_sum_word_exponent hc (zero_le_one.trans hE) k q
  refine ⟨r,?_⟩
  intro X hX T μ hT hμ hu b I S Ω H price L V P sL sV sP form full grad raw t i hi j l
  let M := E*(1+H)^3
  have x₀ := (zero_lt_two.trans_le hX).le
  have hH : 0 ≤ H := mul_nonneg hc (pow_nonneg x₀ _)
  have m₀ : 0 ≤ M := mul_nonneg (zero_le_one.trans hE) (pow_nonneg (by linarith) _)
  let n := l.length+j
  have combined : price q j l+M^(n+1)*(n.factorial:ℝ)^2 ≤ price r j l := by
    simpa only [price,n,H,M,add_mul] using mul_le_mul_of_nonneg_right (pack X hX n) (sq_nonneg (n.factorial:ℝ))
  have Pj := raw t i hi j l
  have physical := profileMixedJet_add_mean hT sV sP sL.snd form t i j l
  by_cases hj : j = 0
  · subst j
    let d := List.replicate i ((1,0):SpaceTime)
    let f (x : Space) := orderedDerivativeWithin S d (fun z => (L z).snd) (t,x)
    let U := orderedDerivative (l.map axis) f
    let c := M^(l.length+1)*(l.length.factorial:ℝ)^2
    let ε := μ^(if i+l.length = 0 then 1 else 2 : ℕ)
    have e₀ : 0 ≤ ε := pow_nonneg hμ _
    have c₀ : 0 ≤ c := mul_nonneg (pow_nonneg m₀ _) (sq_nonneg _)
    have sharp : μ^2 ≤ ε := by
      dsimp only [ε]
      split
      · simpa only [pow_one,sq,mul_one] using (mul_le_mul_of_nonneg_left hu hμ)
      · exact le_rfl
    have addCost : price q 0 l+c ≤ price r 0 l := by simpa only [n,Nat.add_zero,c] using combined
    have g := word hT hH hμ t b L sL (full t) (grad t).1 (grad t).2 i hi l
    obtain ⟨point,mem,norm⟩ := g
    have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
    have sf : ContDiff ℝ ∞ f := contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hs sL.snd d).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
    have sc : Continuous U := (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ (l.map axis) sf.contDiffOn)).continuous
    have mean : ProfileMixedBounds (fun y : Space × ℝ => U y.1) (ε*c) :=
      .of_spatial sc (mul_nonneg e₀ c₀) (fun x => (point x).trans (mul_le_mul_of_nonneg_right sharp c₀)) mem norm
    have eq : profileMixedJet T V t i 0 l = profileMixedJet T P t i 0 l + (fun y : Space × ℝ => U y.1) :=
      funext fun y => by
        change profileMixedJet T V t i 0 l y = profileMixedJet T P t i 0 l y + U y.1
        simpa only [U,f,d,if_pos rfl,ite_true] using physical y
    have p₀ : 0 ≤ price q 0 l := mul_nonneg (pow_nonneg x₀ _) (sq_nonneg _)
    have sum : μ^2*price q 0 l+ε*c ≤ ε*price r 0 l := calc
      _ ≤ ε*price q 0 l+ε*c := add_le_add (mul_le_mul_of_nonneg_right sharp p₀) (le_refl _)
      _ = ε*(price q 0 l+c) := (mul_add _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left addCost e₀
    rw [eq]
    refine ⟨fun y => (norm_add_le _ _).trans ?_,?_⟩
    · calc
        _ ≤ μ^2*price q 0 l+μ^2*c := add_le_add (Pj.1 y) (point y.1)
        _ = μ^2*(price q 0 l+c) := (mul_add _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left addCost (sq_nonneg μ)
    · simpa only [Nat.add_zero] using (Pj.add mean).mono sum
  · have eq : profileMixedJet T V t i j l = profileMixedJet T P t i j l :=
      funext fun y => by simpa only [if_neg hj,add_zero] using physical y
    have cost : price q j l ≤ price r j l := (le_add_of_nonneg_right
      (mul_nonneg (pow_nonneg m₀ _) (sq_nonneg _))).trans combined
    have rate := Pj.mono (mul_le_mul_of_nonneg_left cost (sq_nonneg μ))
    rw [eq,if_neg (by omega : i+j+l.length ≠ 0)]
    exact ⟨rate.1,rate⟩

end ChaplyginBlowup.Seed
