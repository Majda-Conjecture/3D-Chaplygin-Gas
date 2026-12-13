import ChaplyginBlowup.SeedSeparatedProfileMixedNorms
import ChaplyginBlowup.SoundProfileExpansion

/-! On the seed slab the undifferentiated mean sound may have only a
linear Mach bound in L². Its pointwise bound and every nonzero mixed
derivative have the quadratic bound. A purely incoming sound retains
the quadratic bound even in undifferentiated L². -/
noncomputable section
open Set MeasureTheory
namespace ChaplyginBlowup.Seed
open Acoustic Angle

def CompletedProfileMixedGrades (T X μ : ℝ) (b q : ℕ) (U : SoundProfile) : Prop :=
  ∀ (t : Icc (0:ℝ) T) i, i ≤ b → ∀ j (l : List (Fin 3)),
    let size := X^(q*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
    let scalar := profileMixedJet T (fun e => (U e).snd) t i j l
    ProfileMixedBounds (profileMixedJet T (fun e => (U e).fst) t i j l)
      (μ^(if i=0 then 1 else 2 : ℕ)*size) ∧ (∀ y, ‖scalar y‖ ≤ μ^2*size) ∧
    ProfileMixedBounds scalar (μ^(if i+j+l.length=0 then 1 else 2 : ℕ)*size)

def IncomingProfileMixedGrades (T X μ : ℝ) (b q : ℕ) (U : SoundProfile) : Prop :=
  ∀ (t : Icc (0:ℝ) T) i, i ≤ b → ∀ j (l : List (Fin 3)),
    let size := X^(q*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
    ProfileMixedBounds (profileMixedJet T (fun e => (U e).fst) t i j l)
      (μ^(if i=0 then 1 else 2 : ℕ)*size) ∧
    ProfileMixedBounds (profileMixedJet T (fun e => (U e).snd) t i j l) (μ^2*size)

private theorem zero_word {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (d : List E) : orderedDerivativeWithin S d (0 : E → ℝ) = 0 := by
  induction d with
  | nil => rfl
  | cons v d ih =>
    funext x
    change fderivWithin ℝ (orderedDerivativeWithin S d (0 : E → ℝ)) S x v = 0
    rw [ih,fderivWithin_zero]
    rfl

/-- All mixed scalar jets of the leading purely transverse profile vanish. -/
theorem physical_scalar_zero_of_profile {U : SoundProfile} (zero : ∀ e, (U e).snd=0)
    (T t : ℝ) (i j : ℕ) (l : List (Fin 3)) {B : ℝ} (hB : 0 ≤ B) :
    ProfileMixedBounds (profileMixedJet T (fun e => (U e).snd) t i j l) B := by
  have scalar : (fun e => (U e).snd) = (0 : SpaceTime × ℝ → ℝ) := funext zero
  have empty : profileMixedJet T (0 : SpaceTime × ℝ → ℝ) t i j l = 0 := by
    funext y
    simp only [profileMixedJet,zero_word,Pi.zero_apply]
    exact congrFun (orderedDerivative_zero (E := ℝ) (l.map axis)) y.1
  rw [scalar,empty]
  refine ⟨fun y => by simpa using hB,fun θ => ⟨MemLp.zero,by simpa using hB⟩,MemLp.zero,?_⟩
  simpa using mul_nonneg (Real.sqrt_nonneg period) hB

end ChaplyginBlowup.Seed
