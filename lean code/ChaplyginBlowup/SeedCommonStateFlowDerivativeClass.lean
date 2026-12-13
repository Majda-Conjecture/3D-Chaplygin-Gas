import ChaplyginBlowup.SeedFullParticleFlowDerivativeClass
import ChaplyginBlowup.SeedPhysicalStateDerivativeClass

/-! One choice of derivative parameters for all five fields in
eq:round7-exact-seed-class, for the same state and particle flow. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup.Seed
open Acoustic

theorem exists_common_seed_state_flow_derivative_class {f : Flow} {T a R B A r H : ℝ}
    (hT : 0 < T) (state : WeightedSeedStateClass f T a R B)
    (smooth : ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc 0 T ×ˢ (univ : Set Space)))
    (Φ : ℝ → Space ≃ₜ Space) (oneH : 1 ≤ H) (oner : 1 ≤ r) (nonA : 0 ≤ A)
    (flow : SeedFlowSpatialTimeJets T a R A r H Φ) :
    let I := Icc (0:ℝ) T
    ∃ H' r' A' : ℝ, 1 ≤ H' ∧ 1 ≤ r' ∧ 0 ≤ A' ∧
      Real.log H'+Real.log r'+A' ≤ B+(Real.log H+Real.log r+A) ∧
      SeedFlowSpatialTimeJets T a R A' r' H' Φ ∧
      ∀ (i : Fin 3) (t : I), WeightedSpatialJets a R A' r' H'
        (fun x => iteratedDerivWithin i.val (fun s => flowSoundField f (s,x)) I (t:ℝ)) := by
  intro I
  obtain ⟨M,s,D,oneM,ones,nonD,cost,jets⟩ := state.physical_state_time_jets hT smooth
  let H' := M*H
  let r' := s*r
  let A' := D+A
  have Hp := zero_lt_one.trans_le oneH
  have rp := zero_lt_one.trans_le oner
  have Mp := zero_lt_one.trans_le oneM
  have sp := zero_lt_one.trans_le ones
  have pay : Real.log H'+Real.log r'+A' ≤ B+(Real.log H+Real.log r+A) := by
    dsimp only [H',r',A']
    rw [Real.log_mul Mp.ne' Hp.ne',Real.log_mul sp.ne' rp.ne']
    linarith only [cost]
  have from_flow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Space → E}
      (data : WeightedSpatialJets a R A r H F) : WeightedSpatialJets a R A' r' H' F :=
    data.mono (le_add_of_nonneg_left nonD) rp.le (le_mul_of_one_le_left rp.le ones)
      Hp.le (le_mul_of_one_le_left Hp.le oneM)
  refine ⟨H',r',A',one_le_mul_of_one_le_of_one_le oneM oneH,one_le_mul_of_one_le_of_one_le ones oner,
    add_nonneg nonD nonA,pay,?_,fun i t => ?_⟩
  · intro i t
    exact ⟨from_flow (flow i t).1,from_flow (flow i t).2.1,from_flow (flow i t).2.2.1,from_flow (flow i t).2.2.2⟩
  · exact (jets i t).mono (le_add_of_nonneg_right nonA) sp.le (le_mul_of_one_le_right sp.le oner)
      Mp.le (le_mul_of_one_le_right Mp.le oneH)

end ChaplyginBlowup.Seed
