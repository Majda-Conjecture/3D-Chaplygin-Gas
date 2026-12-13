import ChaplyginBlowup.SeedDifferentiatedScalarProfile
import ChaplyginBlowup.SeedMeanTimeSourceInputs
import ChaplyginBlowup.SeedMeanInputsMonotone

/-! The mean source at any profile index uses the actual derivatives of the
preceding profiles and of the incoming longitudinal velocity. Only the
pointwise estimate is needed for an undifferentiated sound factor. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem mean_source_inputs_of_physical_profiles {T X μ Hm Rm : ℝ} (hT : 0 < T) (hX : 2 ≤ X)
    (hμ : 0 ≤ μ) (hM : 0 ≤ Hm) (hR : 0 ≤ Rm) (k b n : ℕ) (hn : 2 ≤ n)
    (m : SpaceTime → Space) (U : ℕ → SoundProfile) (t : Icc (0:ℝ) T) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let R := X^k
    let H := 1+Hm+Rm+16*R^2+16*R
    let size (j : ℕ) (l : List (Fin 3)) := X^(k*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
    (∀ p, 1 ≤ p → p ≤ n → ContDiffOn ℝ ∞ (U p) Ω) →
    (∀ i ≤ b, SpatialGevreySup (fun x => orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime)) m (t,x))
      (Hm*μ^(if i = 0 then 0 else 1)) Rm) →
    (∀ p, 1 ≤ p → p ≤ n → ∀ i ≤ b, ∀ j (l : List (Fin 3)),
      ProfileMixedBounds (profileMixedJet T (fun e => (U p e).fst) t i j l) (μ^(if i = 0 then 1 else 2 : ℕ)*size j l)) →
    (∀ p, 1 ≤ p → p < n → ∀ i ≤ b, ∀ l y,
      ‖profileMixedJet T (fun e => (U p e).snd) t i 0 l y‖ ≤ μ^2*size 0 l) →
    (∀ p, 1 ≤ p → p < n → ∀ i ≤ b, ∀ j (l : List (Fin 3)), 0 < j+l.length →
      ProfileMixedBounds (profileMixedJet T (fun e => (U p e).snd) t i j l) (μ^2*size j l)) →
    ∀ θ, MeanSourceTimeInputs T μ H H n b t m U θ := by
  intro S Ω R H size reg gm velocity soundValue soundDiff θ i hi d e V A
  let ε := μ^(if i = 0 then 1 else 2 : ℕ)
  have e₀ : 0 ≤ ε := pow_nonneg hμ _
  have he : μ^(1+e) = ε := by dsimp only [e,ε]; split <;> rfl
  have x₀ := (zero_lt_two.trans_le hX).le
  have r₁ : 1 ≤ R := one_le_pow₀ (one_le_two.trans hX)
  have r₀ := zero_le_one.trans r₁
  have sq := sq_nonneg R
  have big : 16*R ≤ H := by dsimp only [H]; linarith only [sq,hM,hR]
  have big₂ : 16*R^2 ≤ H := by dsimp only [H]; linarith only [r₀,hM,hR]
  have hr : R ≤ H := (by linarith only [r₀] : R ≤ 16*R).trans big
  have r4 : 4*R ≤ H := (by linarith only [r₀] : 4*R ≤ 16*R).trans big
  have r16 : 4*(4*R) ≤ H := (by ring : 4*(4*R) = 16*R).le.trans big
  have hDm : Rm ≤ H := by dsimp only [H]; linarith only [r₀,sq,hM]
  have hNm : Hm ≤ H := by dsimp only [H]; linarith only [r₀,sq,hR]
  have vPay : ε*R ≤ V := by
    change ε*R ≤ H*μ^(1+e)
    rw [he,mul_comm ε R]
    exact mul_le_mul_of_nonneg_right hr e₀
  have velocities (p : ℕ) (hp : 1 ≤ p) (hnp : p ≤ n) := fixed_angle_profile_rates hT x₀ e₀ t i 0 k
    (reg p hp hnp).fst (fun l => velocity p hp hnp i hi 0 l) θ
  have us (p : ℕ) (hp : 1 ≤ p) (hnp : p ≤ n) :
      SpatialGevreySup (fun x => orderedDerivativeWithin S d (fun z => (U p (z,θ)).fst) (t,x)) V H := by
    have rate := (velocities p hp hnp).2
    simp only [List.replicate_zero,orderedDerivativeWithin,pow_zero,Nat.factorial_zero,Nat.cast_one,one_pow,mul_one] at rate
    exact spatialGevreySup_mono (mul_nonneg e₀ r₀) (by positivity) vPay r4 rate
  have smallR (a : ℝ) (ha : 0 ≤ a) : 4*R^2*a ≤ H*a :=
    mul_le_mul_of_nonneg_right ((by linarith only [sq] : 4*R^2 ≤ 16*R^2).trans big₂) ha
  have angle {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
      [SecondCountableTopology F] {P : SoundProfile} (π : SoundState →L[ℝ] F) (sP : ContDiffOn ℝ ∞ P Ω)
      {a : ℝ} (ha : 0 ≤ a)
      (estimate : ∀ l, ProfileMixedBounds (profileMixedJet T (π ∘ P) t i 1 l) (a*size 1 l)) :
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S d (fun z => π (fderivWithin ℝ P Ω (z,θ) (0,1))) (t,x)) (H*a) H := by
    have ag := (fixed_angle_profile_rates hT x₀ ha t i 1 k (π.contDiff.comp_contDiffOn sP) estimate θ).1
    have here (x : Space) : (t.val,x) ∈ S := ⟨t.property,mem_univ _⟩
    have eq := funext fun x : Space => closed_profile_angle_component_time hT π sP i θ (here x)
    rw [eq]
    apply spatialGevreyL2_mono (by positivity) (by positivity) _ r4 ag
    calc
      a*R*(4*R)^1*((1:ℕ).factorial:ℝ)^2 = 4*R^2*a := by norm_num; ring
      _ ≤ H*a := smallR a ha
  have vu : H*ε = V := by change H*ε = H*μ^(1+e); rw [he]
  have one := one_le_two.trans hn
  refine ⟨spatialGevreySup_mono (by positivity) hR (mul_le_mul_of_nonneg_right hNm (pow_nonneg hμ _)) hDm (gm i hi),
    ?_,us n one le_rfl,?_⟩
  · intro p hp hpN
    have sp := reg p hp hpN.le
    have cSup : SpatialGevreySup (fun x => orderedDerivativeWithin S d (fun z => (U p (z,θ)).snd) (t,x)) A H := by
      intro l x
      have eq := physical_profile_fixed_angle_word hT t i 0 θ l sp.snd
      have atx := soundValue p hp hpN i hi l (x,θ)
      rw [congrFun eq x] at atx
      simp only [List.replicate_zero,orderedDerivativeWithin] at atx
      apply atx.trans
      change μ^2*(X^(k*(l.length+0+1))*((l.length+0).factorial:ℝ)^2) ≤ (H*μ^2)*H^l.length*(l.length.factorial:ℝ)^2
      calc
        _ = ((R*μ^2)*R^l.length)*(l.length.factorial:ℝ)^2 := by rw [Nat.add_zero,pow_mul,pow_succ]; dsimp only [R]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hr (sq_nonneg μ))
          (pow_le_pow_left₀ r₀ hr _) (pow_nonneg r₀ _) (mul_nonneg (r₀.trans hr) (sq_nonneg μ))) (sq_nonneg _)
    refine ⟨us p hp hpN.le,cSup,fun a => ⟨?_,?_⟩,fun _ => ⟨?_,?_⟩⟩
    · have estimate := (velocities p hp hpN.le).1
      simp only [List.replicate_zero,orderedDerivativeWithin,pow_zero,Nat.factorial_zero,Nat.cast_one,one_pow,mul_one] at estimate
      have gr := closed_profile_gradient_component_rate hT (mul_nonneg e₀ r₀) (show 0 ≤ 4*R by positivity)
        (fst ℝ Space ℝ) t i θ sp estimate a
      apply spatialGevreyL2_mono (by positivity) (by positivity) _ r16 gr
      calc
        4*(4*R)*(ε*R) = (16*R^2)*ε := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right big₂ e₀).trans vu.le
    · have gr := profile_component_gradient_from_positive_words hT x₀ (sq_nonneg μ) t i k (snd ℝ Space ℝ) sp (by
        intro l hl β
        have bound := (soundDiff p hp hpN i hi 0 l (by simpa only [Nat.zero_add] using List.length_pos_iff.mpr hl)).2.1 β
        simpa only [size,Nat.add_zero,Function.comp_def,ContinuousLinearMap.coe_snd'] using bound) θ a
      exact spatialGevreyL2_mono (by positivity) (by positivity) (smallR _ (sq_nonneg μ)) r4 gr
    · rw [← vu]
      exact angle (fst ℝ Space ℝ) sp e₀ (fun l => velocity p hp hpN.le i hi 1 l)
    · exact angle (snd ℝ Space ℝ) sp (sq_nonneg μ) (fun l => soundDiff p hp hpN i hi 1 l (by omega))
  · rw [← vu]
    exact angle (fst ℝ Space ℝ) (reg 1 le_rfl one) e₀ (fun l => velocity 1 le_rfl one i hi 1 l)

end ChaplyginBlowup.Seed
