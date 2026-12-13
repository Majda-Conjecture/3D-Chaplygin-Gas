import ChaplyginBlowup.SoundProfileSlabRemainder
import ChaplyginBlowup.SeedSlowProductComponentGrades
import ChaplyginBlowup.SeedTransverseCancelledField

/-! The two finite sums of the original unaveraged force, using the
derivative on the closed slab at its time faces. -/
noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

def profileKnownForceWithin (S : Set SpaceTime) (n : ℕ) (m : SpaceTime → Space)
    (V : ℕ → SoundProfile) (y : SpaceTime × ℝ) : SoundState :=
  let D (k : ℕ) := fderivWithin ℝ (V k) (S ×ˢ (univ : Set ℝ)) y
  (∑ ij ∈ profileLevelPairs 1 (n-1) n,
    soundSpaceOperator (V ij.1 y) ((D ij.2).comp (inl ℝ SpaceTime ℝ)))+
    ∑ ij ∈ profileLevelPairs 2 (n-1) (n+1),
      profileFastProduct (m y.1) (V ij.1 y) (D ij.2 (0,1))

theorem profileKnownForceWithin_eq_open {S : Set SpaceTime} (n : ℕ) (m : SpaceTime → Space)
    (V : ℕ → SoundProfile) {y : SpaceTime × ℝ} (hy : S ∈ 𝓝 y.1) :
    profileKnownForceWithin S n m V y = profileKnownForce n (m y.1) V y := by
  have near : S ×ˢ (univ : Set ℝ) ∈ 𝓝 y := prod_mem_nhds hy Filter.univ_mem
  simp only [profileKnownForceWithin,profileKnownForce,profileSlowJet,profileAngleDerivative,
    fderivWithin_of_mem_nhds near]

theorem profileKnownForceWithin_contDiffOn {S : Set SpaceTime} (hs : UniqueDiffOn ℝ S)
    {n : ℕ} (hn : 1 ≤ n) {m : SpaceTime → Space} {V : ℕ → SoundProfile}
    (sm : ContDiffOn ℝ ∞ m S) (reg : ∀ k ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V k) (S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (profileKnownForceWithin S n m V) (S ×ˢ univ) := by
  let Ω := S ×ˢ (univ : Set ℝ)
  have ho : UniqueDiffOn ℝ Ω := hs.prod uniqueDiffOn_univ
  have sq := reg n (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩)
  have s₁ := reg 1 (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩)
  let extra (y : SpaceTime × ℝ) : SoundState :=
    (⟪m y.1,(V n y).fst⟫_ℝ • (fderivWithin ℝ (V 1) Ω y (0,1)).fst,0)
  have sExtra : ContDiffOn ℝ ∞ extra Ω :=
    (((sm.comp contDiff_fst.contDiffOn (fun _ hy => hy.1)).inner ℝ sq.fst).smul
      (((s₁.fderivWithin ho (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := ((0,1):SpaceTime × ℝ)))).fst)).prodMk
      contDiffOn_const
  apply ((meanProfileIntegrandWithin_contDiffOn hs hn sm reg).sub sExtra).congr
  intro y _
  change profileKnownForceWithin S n m V y = (profileKnownForceWithin S n m V y+extra y)-extra y
  exact (add_sub_cancel_right _ _).symm

theorem profileKnownForceWithin_coordinate_expansion {T : ℝ} (n : ℕ) (m : SpaceTime → Space)
    (V : ℕ → SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let J (j : ℕ) (y : SpaceTime × ℝ) := fderiv ℝ (fun x => V j ((y.1.1,x),y.2)) y.1.2
    let raw (y : SpaceTime × ℝ) :=
      (∑ ij ∈ profileLevelPairs 1 (n-1) n, ∑ h : Fin 3,
        profileFastProduct (axis h) (V ij.1 y) (J ij.2 y (axis h)))+
      ∑ ij ∈ profileLevelPairs 2 (n-1) (n+1),
        profileFastProduct (m y.1) (V ij.1 y) (fderivWithin ℝ (V ij.2) Ω y (0,1))
    (∀ j ∈ Finset.Icc 1 (n-1), DifferentiableOn ℝ (V j) Ω) →
    EqOn (profileKnownForceWithin S n m V) raw Ω := by
  intro S Ω J raw regular y hy
  dsimp only [raw,profileKnownForceWithin]
  apply congrArg (fun z : SoundState => z+_)
  apply Finset.sum_congr rfl
  intro ij hij
  have hj : ij.2 ∈ Finset.Icc 1 (n-1) :=
    (Finset.mem_product.mp (Finset.mem_filter.mp hij).1).2
  rw [slow_product_as_coordinate_products]
  apply Finset.sum_congr rfl
  intro h _
  apply congrArg (profileFastProduct (axis h) (V ij.1 y))
  exact congrArg (fun L : Space →L[ℝ] SoundState => L (axis h))
    (profile_spatial_fderiv_within (I := Icc (0:ℝ) T) (regular ij.2 hj) y hy).symm

end ChaplyginBlowup.Seed
