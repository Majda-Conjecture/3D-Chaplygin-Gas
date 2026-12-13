import ChaplyginBlowup.SeedPhysicalProfileSliceRates
import ChaplyginBlowup.OrderedPartitionCombinatorics

/-! Fixed-angle differentiation in the mean source. The undifferentiated
spatial L² norm of the mean sound component may cost one power of Mach.
The spatial derivative below uses only jets containing a spatial letter. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Angle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem physical_profile_fixed_angle_word {T : ℝ} (hT : 0 < T) (t : Icc (0:ℝ) T)
    (i j : ℕ) (θ : ℝ) (l : List (Fin 3)) {U : SpaceTime × ℝ → E} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ U Ω → (fun x : Space => profileMixedJet T U t i j l (x,θ)) =
      orderedDerivative (l.map axis) (fun x => orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime))
        (fun z => orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ)) U (z,θ)) (t,x)) := by
  intro S Ω su
  have eq := funext (fun x : Space => (profile_time_angle_exchange hT i j su (t,x) ⟨t.property,mem_univ x⟩ θ).symm)
  funext x
  exact congrArg (fun g => orderedDerivative (l.map axis) g x) eq

theorem profile_component_gradient_from_positive_words {T X ε : ℝ} (hT : 0 < T) (hX : 0 ≤ X) (hε : 0 ≤ ε)
    (t : Icc (0:ℝ) T) (i k : ℕ) (π : E →L[ℝ] F) {U : SpaceTime × ℝ → E} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let R := X^k
    ContDiffOn ℝ ∞ U Ω →
    (∀ l : List (Fin 3), l ≠ [] → ∀ θ : ℝ,
      let f (x : Space) := profileMixedJet T (π ∘ U) t i 0 l (x,θ)
      MemLp f 2 volume ∧ lpNorm f 2 volume ≤ ε*(X^(k*(l.length+1))*(l.length.factorial:ℝ)^2)) →
    ∀ (θ : ℝ) (a : Fin 3), SpatialGevreyL2 (fun x => orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime))
      (fun z => π (fderivWithin ℝ U Ω (z,θ) ((0,axis a),0))) (t,x)) (4*R^2*ε) (4*R) := by
  intro S Ω R su bounds θ a
  let g (x : Space) := orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime)) (fun z => π (U (z,θ))) (t,x)
  have Q := π.contDiff.comp_contDiffOn su
  have dx : (fun x => orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime))
      (fun z => π (fderivWithin ℝ U Ω (z,θ) ((0,axis a),0))) (t,x)) = directional (axis a) g :=
    funext (closed_profile_spatial_component_time hT π su t i θ (axis a))
  rw [dx]
  intro l
  have exactWord : (fun x : Space => profileMixedJet T (π ∘ U) t i 0 (l++[a]) (x,θ)) =
      orderedDerivative (l.map axis) (directional (axis a) g) := by
    rw [physical_profile_fixed_angle_word hT t i 0 θ (l++[a]) Q,List.map_append,List.map_singleton,orderedDerivative_append_eq]
    rfl
  obtain ⟨mem,rate⟩ := bounds (l++[a]) (by simp) θ
  rw [exactWord] at mem rate
  refine ⟨mem,rate.trans ?_⟩
  simp only [List.length_append,List.length_singleton]
  let n := l.length
  have hr : 0 ≤ R := pow_nonneg hX _
  have shift := factorial_add_sq_le n 1
  simp only [pow_one,Nat.factorial_one,Nat.cast_one,one_pow,mul_one] at shift
  calc
    ε*(X^(k*((n+1)+1))*((n+1).factorial:ℝ)^2) = (ε*(R^n*R^2))*((n+1).factorial:ℝ)^2 := by
      rw [pow_mul,pow_succ,pow_succ]; dsimp only [R]; ring
    _ ≤ (ε*(R^n*R^2))*((4:ℝ)^n*(n.factorial:ℝ)^2*4) := mul_le_mul_of_nonneg_left shift (by positivity)
    _ = (4*R^2*ε)*(4*R)^n*(n.factorial:ℝ)^2 := by rw [mul_pow]; ring

end ChaplyginBlowup.Seed
