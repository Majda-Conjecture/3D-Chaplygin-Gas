import ChaplyginBlowup.SeedMeanPositiveTimeGevrey
import ChaplyginBlowup.SeedFixedHistoryBaseTimeGrades
import ChaplyginBlowup.SoundWeightedQuadratic

/-! Higher positive time derivatives of the actual mean, after slow-time
energy supplies its value and first time derivative. The coefficient field
and its time jets come from the same prepared flow. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

theorem PreparedFiniteSeedHistory.mean_higher_time_grades (b : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ base C : ℝ, ∃ deg : ℕ, 1 ≤ base ∧ 0 < C ∧ ∀ x ≥ base,
      ∃ D S₀ : ℝ, 0 < D ∧ 0 < S₀ ∧ D ≤ C*x^deg ∧ S₀ ≤ C*x^deg ∧
      ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 → ∀ {N : ℕ} {w : Flow}
        {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
      let T := τ/μ
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
      let E := soundFibreEquiv
      ∀ L F : SpaceTime → SoundState, ContDiffOn ℝ ∞ L S → ContDiffOn ℝ ∞ F S →
        EqOn (soundJetLinearizationWithin S W L) F S →
        (∀ t : I, SpatialGevreyL2 (fun y => E (L (t,y))) (x*μ) x ∧
          SpatialGevreyL2 (fun y => soundSlabTimeJet S (E ∘ L) 1 (t,y)) (x*μ^2) x) →
        (∀ (t : I) j, 0 < j → j ≤ b →
          SpatialGevreyL2 (fun y => soundSlabTimeJet S (E ∘ F) j (t,y)) (x*μ^3) x) →
        ∀ j, 0 < j → j ≤ b+1 → ∀ t : I,
          SpatialGevreyL2 (fun y => soundSlabTimeJet S (E ∘ L) j (t,y)) (D*μ^2) S₀ := by
  obtain ⟨Cz,Rz,hCz,hRz,background⟩ := PreparedFiniteSeedHistory.base_positiveTimeGrades b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨C,d,hC,theory⟩ := exists_soundSlab_linearForced_positiveTimeGevrey_polynomial b
  let base := 1+M+r⁻¹+Cz+Rz
  have hb : 1 ≤ base := by dsimp only [base]; have := inv_pos.mpr hr; linarith
  refine ⟨base,C,d,hb,hC,?_⟩
  intro x hx
  have xp := zero_lt_one.trans_le (hb.trans hx)
  obtain ⟨D,S₀,hD,hS₀,hDx,hRx,solve⟩ := theory x (hb.trans hx) xp xp xp.le xp le_rfl le_rfl le_rfl le_rfl
  refine ⟨D,S₀,hD,hS₀,hDx,hRx,?_⟩
  intro X τ μ hτ hμ hu N w φ m a P₂ V K data T I S W E L F hL hF eq first src
  have hT : 0 < T := div_pos hτ hμ
  have hz := background hτ hμ hu data
  obtain ⟨_,_,⟨Z,Y,_,read,sx,rep,_,_,_,bounds⟩,_,_,_,hW,_⟩ := data
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have diff := soundLinearizationWithin_eq_fibre_coordinates hS (hW.differentiableOn (by simp)) (hL.differentiableOn (by simp))
  have coords : EqOn (fun z => fderivWithin ℝ (E ∘ L) S z (1,0))
      (fun z => E (F z)+∑ i : Fin 3,
        (soundPrincipal (axis i) (E (W z)) (fderivWithin ℝ (E ∘ L) S z (0,axis i))+
         soundPrincipal (axis i) (E (L z)) (fderivWithin ℝ (E ∘ W) S z (0,axis i)))) S := by
    intro z he
    have c := diff he
    change E (soundJetLinearizationWithin S W L z) = _ at c
    rw [eq he] at c
    dsimp only at c ⊢
    rw [Finset.sum_add_distrib]
    exact eq_add_of_sub_eq c.symm
  have invr := inv_pos.mpr hr
  have mx : M ≤ x := by dsimp only [base] at hx; linarith
  have rx : r⁻¹ ≤ x := by dsimp only [base] at hx; linarith
  have zx : Cz ≤ x := by dsimp only [base] at hx; linarith
  have rzx : Rz ≤ x := by dsimp only [base] at hx; linarith
  have zer (t : I) : SpatialGevreyL2 (fun y => E (W (t,y))-soundRest) x x := by
    have g : SpatialGevreyL2 (Z [] t : Space → AcousticFibre) (M*μ) r⁻¹ := by
      refine spatialGevreyL2_of_physicalWords 5 hr _ (fun l => Y l t) ?_ (fun j => (bounds t j).1)
      intro l
      exact (rep l t).trans (Filter.Eventually.of_forall fun y => congrFun
        (soundSpatialJets_eq_orderedDerivative _ (fun i z => sx i t z) l) y)
    have val (y : Space) : E (W (t,y))-soundRest = Z [] t y := by rw [read t y]; abel
    simp_rw [val]
    exact spatialGevreyL2_mono (mul_nonneg hM.le hμ.le) invr.le ((mul_le_of_le_one_right hM.le hu).trans mx) rx g
  have q : μ^2 ≤ 1 := pow_le_one₀ hμ.le hu
  apply solve hT (sq_nonneg μ) q (E ∘ W) (E ∘ L) (E ∘ F) (E.contDiff.comp_contDiffOn hW)
    (E.contDiff.comp_contDiffOn hL) (E.contDiff.comp_contDiffOn hF) coords
  · intro t
    exact ⟨zer t,spatialGevreyL2_mono (mul_nonneg xp.le hμ.le) xp.le (mul_le_of_le_one_right xp.le hu) le_rfl (first t).1⟩
  · intro t j hj hjb
    have power : μ^3 ≤ μ^2 := by simpa only [pow_succ μ 2,mul_one] using mul_le_mul_of_nonneg_left hu (sq_nonneg μ)
    exact ⟨spatialGevreyL2_mono (mul_nonneg hCz.le (sq_nonneg μ)) hRz.le
      (mul_le_mul_of_nonneg_right zx (sq_nonneg μ)) rzx (hz j hj (by omega) t),
      spatialGevreyL2_mono (mul_nonneg xp.le (pow_nonneg hμ.le 3)) xp.le
        (mul_le_mul_of_nonneg_left power xp.le) le_rfl (src t j hj hjb)⟩
  · exact fun t => (first t).2

end ChaplyginBlowup.Seed
