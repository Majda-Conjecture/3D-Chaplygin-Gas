import ChaplyginBlowup.SoundFriedrichsSpatialProduct
import ChaplyginBlowup.SpatialMollifierAdjoint

/-! Exact energy derivative on each word of coordinate derivatives of
the same Friedrichs solution. The outer mollifier moves to the test
factor by the genuine spatial Hilbert adjoint identity. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

local notation "L²" => HilbertSpatialL2 AcousticFibre

def differentiatedFriedrichsDirection (n : ℕ) (i : Fin 3) (u : List Space → L²)
    (l : List Space) : L² :=
  let B := soundMollifiedMultiplier n u (axis i)
  let q := fun j => spatialMollifier n (u (j ++ [axis i]))
  B [] (q l)+spatialWeakCommutator B q l

private theorem weakDerivative_finsetSum {ι : Type*} (s : Finset ι) {e : Space}
    (u du : ι → L²) (h : ∀ i ∈ s, IsSpatialWeakDerivative e (u i) (du i)) :
    IsSpatialWeakDerivative e (∑ i ∈ s, u i) (∑ i ∈ s, du i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro φ; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

set_option maxHeartbeats 5800000 in
theorem spatialMollifierJet_soundFriedrichs (n : ℕ) (u : List Space → L²)
    (hu : ∀ l e, IsSpatialWeakDerivative e (u l) (u (e :: l))) (l : List Space) :
    spatialMollifierJet n l (∑ i : Fin 3, soundFriedrichsDirection n i (u [])) =
      spatialMollifier n (∑ i : Fin 3, differentiatedFriedrichsDirection n i u l) := by
  let F (j : List Space) := ∑ i : Fin 3, differentiatedFriedrichsDirection n i u j
  have h₀ : F [] = ∑ i : Fin 3, soundFriedrichsDirection n i (u []) :=
    Finset.sum_congr rfl (fun i _ => (soundFriedrichsDirection_weakDerivatives n i u hu 0).1)
  have hF (j : List Space) (e : Space) : IsSpatialWeakDerivative e (F j) (F (e :: j)) :=
    weakDerivative_finsetSum Finset.univ _ _ fun i _ =>
      (soundFriedrichsDirection_weakDerivatives n i u hu (j.length+1)).2 j e (Nat.lt_succ_self _)
  rw [← h₀]
  exact spatialMollifierJet_eq_of_weakDerivatives n F hF l

set_option maxHeartbeats 4700000 in
theorem soundFriedrichs_hasDerivAt_spatialEnergy {n : ℕ} {U : ℝ → List Space → L²}
    {t : ℝ} (hu : ∀ l e, IsSpatialWeakDerivative e (U t l) (U t (e :: l)))
    (hD : ∀ l, HasDerivAt (fun s => U s l)
      (spatialMollifierJet n l (∑ i : Fin 3, soundFriedrichsDirection n i (U t []))) t)
    (l : List Space) :
    HasDerivAt (fun s => ‖U s l‖^2)
      (2*∑ i : Fin 3, ⟪spatialMollifier n (U t l),differentiatedFriedrichsDirection n i (U t) l⟫) t := by
  let F := ∑ i : Fin 3, differentiatedFriedrichsDirection n i (U t) l
  have h := hD l
  rw [spatialMollifierJet_soundFriedrichs n (U t) hu] at h
  change HasDerivAt (fun s => U s l) (spatialMollifier n F) t at h
  have hE := HasDerivAt.inner ℝ h h
  have hAdj : ⟪U t l,spatialMollifier n F⟫ =
      ∑ i : Fin 3, ⟪spatialMollifier n (U t l),differentiatedFriedrichsDirection n i (U t) l⟫ := by
    rw [spatialMollifier_inner n (U t l) F,show F = _ from rfl,inner_sum]
  let S := ∑ i : Fin 3, ⟪spatialMollifier n (U t l),differentiatedFriedrichsDirection n i (U t) l⟫
  have hFlip : ⟪spatialMollifier n F,U t l⟫ = ⟪U t l,spatialMollifier n F⟫ :=
    real_inner_comm _ _
  have he : ⟪U t l,spatialMollifier n F⟫ + ⟪spatialMollifier n F,U t l⟫ = 2*S :=
    (congrArg₂ (· + ·) hAdj (hFlip.trans hAdj)).trans (two_mul S).symm
  simpa only [real_inner_self_eq_norm_sq,he] using hE

end ChaplyginBlowup.Acoustic
