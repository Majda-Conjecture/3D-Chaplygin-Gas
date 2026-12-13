import ChaplyginBlowup.SeedSecondTransverseIntegrandMixed

/-! Numerical estimate of the unaveraged quadratic term on the first
incoming pair, with a spatial radius independent of angular order. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem second_integrand_velocity_from_physical_rates {T X μ M R : ℝ} (hT : 0 < T)
    (hx : 0 ≤ X) (hμ : 0 ≤ μ) (h₁ : μ ≤ 1) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (i j q : ℕ) (t : Icc (0:ℝ) T) (θ : ℝ) (m : SpaceTime → Space) (V : ℕ → SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let α (n : ℕ) := List.replicate n ((0,1):SpaceTime × ℝ)
    let Z := X^q
    let R' := max R (4*Z)
    let D := 16*Z
    let A := (1+16*Z)*Z
    let W (n : ℕ) := D^n*(n.factorial:ℝ)^2
    let E := ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)
    let P := (lsmul ℝ ℝ (E := Space)).flip
    let I := innerSL ℝ (E := Space)
    let Cs := 3*((2:ℝ)^i*‖E‖*(12*R'*A)*Z)*W j
    let Cf := 3*((2:ℝ)^i*‖P‖*A*((2:ℝ)^i*(‖I‖*M*Z)))*W j
    ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ (V 1) Ω → ContDiffOn ℝ ∞ (V 2) Ω →
    (∀ e ∈ Ω, (V 1 e).snd = 0) →
    (∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) m (t,x)) M R) →
    (∀ k ≤ i, ∀ n (l : List (Fin 3)), let bound :=
      μ^(if k=0 then 1 else 2 : ℕ)*(X^(q*(l.length+n+1))*((l.length+n).factorial:ℝ)^2)
      ProfileMixedBounds (profileMixedJet T (fun e => (V 1 e).fst) t k n l) bound ∧
      ProfileMixedBounds (profileMixedJet T (fun e => (V 2 e).fst) t k n l) bound) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i) (fun z => orderedDerivativeWithin Ω (α j)
      (fun e => (meanProfileIntegrandWithin S 2 m V e).fst) (z,θ)) (t,x)) ((Cs+Cf)*μ^2) (2*(4*R')) := by
  intro S Ω d α Z R' D A W E P I Cs Cf sm s1 s2 silent normal inputs
  have z₀ : 0 ≤ Z := pow_nonneg hx _
  have d₀ : 0 ≤ D := by dsimp only [D]; positivity
  have a₀ : 0 ≤ A := by dsimp only [A]; positivity
  have w₀ (n) : 0 ≤ W n := mul_nonneg (pow_nonneg d₀ _) (sq_nonneg _)
  have za : Z ≤ A := by
    have one : (1:ℝ) ≤ 1+16*Z := le_add_of_nonneg_right (mul_nonneg (by norm_num) z₀)
    simpa only [A,one_mul] using mul_le_mul_of_nonneg_right one z₀
  have az : 16*Z*Z ≤ A := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) z₀
  let η (k : ℕ) := μ^(if k=0 then 1 else 2 : ℕ)
  have weak (k) : η k ≤ μ := by
    dsimp only [η]
    split
    · simp
    · simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left h₁ hμ
  have weakZ (k n) : η k*Z*(4*Z)^n*(n.factorial:ℝ)^2 ≤ (Z*μ)*W n := calc
    _ = (Z*(η k))*(4*Z)^n*(n.factorial:ℝ)^2 := by ring
    _ ≤ (Z*μ)*D^n*(n.factorial:ℝ)^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left (weak k) z₀)
        (pow_le_pow_left₀ (by positivity) (by dsimp only [D]; linarith only [z₀]) n) (by positivity) (by positivity))
      (sq_nonneg _)
    _ = _ := (mul_assoc _ _ _)
  have shift (k n) : η k*Z*(4*Z)^(n+1)*((n+1).factorial:ℝ)^2 ≤ (A*μ)*W n := by
    have fact := factorial_add_sq_le n 1
    simp only [pow_one,Nat.factorial_one,Nat.cast_one,one_pow,mul_one] at fact
    have η₀ : 0 ≤ η k := pow_nonneg hμ _
    calc
      _ ≤ (η k*Z*(4*Z)^(n+1))*((4:ℝ)^n*(n.factorial:ℝ)^2*4) := mul_le_mul_of_nonneg_left fact (by positivity)
      _ = ((16*Z*Z)*η k)*W n := by
        dsimp only [W,D]
        rw [pow_succ,show 16*Z = 4*(4*Z) by ring,mul_pow (4:ℝ) (4*Z)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul az (weak k) η₀ a₀) (w₀ n)
  apply second_integrand_velocity_mixed_grade hT (hR.trans (le_max_left _ _)) d₀ a₀ z₀ hM hμ i j t θ m V sm s1 s2 silent
    (fun k hk => spatialGevreySup_mono hM hR le_rfl (le_max_left _ _) (normal k hk))
  intro n _ k hk
  have amp (h : ℕ) := fixed_angle_profile_rates hT hx (pow_nonneg hμ _) t k h q s1.fst (fun l => (inputs k hk h l).1) θ
  have inc := (fixed_angle_profile_rates hT hx (pow_nonneg hμ _) t k n q s2.fst (fun l => (inputs k hk n l).2) θ).1
  have nonneg (p : ℕ) : 0 ≤ η k*Z*(4*Z)^p*(p.factorial:ℝ)^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hμ _) z₀) (pow_nonneg (by positivity) _)) (sq_nonneg _)
  have big := (weakZ k n).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right za hμ) (w₀ n))
  exact ⟨spatialGevreySup_mono (nonneg n) (by positivity) big (le_max_right _ _) (amp n).2,
    spatialGevreyL2_mono (nonneg n) (by positivity) (weakZ k n) (le_max_right _ _) (amp n).1,
    spatialGevreyL2_mono (nonneg n) (by positivity) (weakZ k n) (le_max_right _ _) inc,
    spatialGevreySup_mono (nonneg (n+1)) (by positivity) (shift k n) (le_max_right _ _) (amp (n+1)).2⟩

end ChaplyginBlowup.Seed
