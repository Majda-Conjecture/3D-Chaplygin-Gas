import ChaplyginBlowup.SymmetricSlabCoefficients
import ChaplyginBlowup.SpatialMollifierJets

/-! The regularized Cauchy trajectory and its entire spatial jet come from
one time primitive. The jet differentiates using the same spatial kernel. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped Topology

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

/-- A spatially mollified time equation preserves the actual mixed jet of
the datum and of the time-integrated forcing. -/
theorem exists_spatialMollifierJet_trajectory {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (x : L²)
    {u f : ℝ → L²} (hf : ContinuousOn f (Icc 0 T))
    (h₀ : u 0 = spatialMollifier n x)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (spatialMollifier n (f t)) t) :
    ∃ J : List Space → ℝ → L²,
      EqOn (J []) u (Icc 0 T) ∧
      (∀ l, J l 0 = spatialMollifierJet n l x) ∧
      (∀ l t, t ∈ Icc 0 T → HasDerivAt (J l) (spatialMollifierJet n l (f t)) t) ∧
      ∀ l e t, IsSpatialWeakDerivative e (J l t) (J (e::l) t) := by
  let p (t : ℝ) := (projIcc 0 T hT t : ℝ)
  have hp : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hfp : Continuous (fun t => f (p t)) := continuousOn_univ.mp
    (hf.comp hp.continuousOn fun t _ => (projIcc 0 T hT t).property)
  let v (t : ℝ) := x + ∫ s in 0..t, f (p s)
  have hv (t : ℝ) : HasDerivAt v (f (p t)) t :=
    (intervalIntegral.integral_hasDerivAt_right (hfp.intervalIntegrable 0 t)
      (hfp.stronglyMeasurableAtFilter volume (𝓝 t)) hfp.continuousAt).const_add x
  have hv₀ : v 0 = x := by simp [v]
  let J (l : List Space) (t : ℝ) := spatialMollifierJet n l (v t)
  have hJ (l : List Space) (t : ℝ) : HasDerivAt (J l) (spatialMollifierJet n l (f (p t))) t :=
    (spatialMollifierJet n l).hasFDerivAt.comp_hasDerivAt t (hv t)
  have hJ₀ (l : List Space) : J l 0 = spatialMollifierJet n l x := congrArg (spatialMollifierJet n l) hv₀
  have hJD (l : List Space) (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt (J l) (spatialMollifierJet n l (f t)) t := by
    simpa only [p,projIcc_of_mem hT ht] using hJ l t
  have hD₀ (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt (J []) (spatialMollifier n (f t)) t := by
    simpa only [spatialMollifierJet_nil] using hJD [] t ht
  refine ⟨J,?_,hJ₀,hJD,fun l e t => spatialMollifierJet_weakDerivative n l e (v t)⟩
  exact eq_of_has_deriv_right_eq
    (fun t ht => (hD₀ t (mem_Icc_of_Ico ht)).hasDerivWithinAt)
    (fun t ht => (hu t (mem_Icc_of_Ico ht)).hasDerivWithinAt)
    (fun t ht => (hD₀ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu t ht).continuousAt.continuousWithinAt) (by
      rw [hJ₀,spatialMollifierJet_nil,h₀])

namespace SymmetricSlabCoefficients

theorem regularised_top_apply {T : ℝ} (S : SymmetricSlabCoefficients T K)
    (n : ℕ) (t : ℝ) (u : L²) :
    S.regularised ⊤ n t u = spatialMollifier n ((∑ i, S.principalOperator t i
      (spatialMollifierDerivative n (axis i) u)) + S.lower t (spatialMollifier n u)) := by
  simp only [regularised,spatialRegularisedGenerator,Submodule.starProjection_top,
    comp_id,comp_apply,add_apply,sum_apply]

theorem exists_regularised_spatialJet {T : ℝ} (hT : 0 ≤ T)
    (S : SymmetricSlabCoefficients T K) (n : ℕ) (x : L²) {u F : ℝ → L²}
    (hF : ContinuousOn F (Icc 0 T)) (h₀ : u 0 = spatialMollifier n x)
    (h : ∀ t ∈ Icc 0 T, HasDerivAt u
      (S.regularised ⊤ n t (u t) + spatialMollifier n (F t)) t) :
    ∃ J : List Space → ℝ → L², EqOn (J []) u (Icc 0 T) ∧
      (∀ l, J l 0 = spatialMollifierJet n l x) ∧
      (∀ l t, t ∈ Icc 0 T → HasDerivAt (J l)
        (spatialMollifierJet n l ((∑ i, S.principalOperator t i
          (spatialMollifierDerivative n (axis i) (u t))) +
          S.lower t (spatialMollifier n (u t)) + F t)) t) ∧
      ∀ l e t, IsSpatialWeakDerivative e (J l t) (J (e::l) t) := by
  let f (t : ℝ) := (∑ i, S.principalOperator t i (spatialMollifierDerivative n (axis i) (u t))) +
    S.lower t (spatialMollifier n (u t)) + F t
  have hu : ContinuousOn u (Icc 0 T) := fun t ht => (h t ht).continuousAt.continuousWithinAt
  have hp (i : Fin 3) : ContinuousOn (fun t => S.principalOperator t i
      (spatialMollifierDerivative n (axis i) (u t))) (Icc 0 T) :=
    (S.principalContinuous i).clm_apply
      ((spatialMollifierDerivative n (axis i)).continuous.comp_continuousOn hu)
  have hB : ContinuousOn (fun t => S.lower t (spatialMollifier n (u t))) (Icc 0 T) :=
    S.lowerContinuous.clm_apply ((spatialMollifier n).continuous.comp_continuousOn hu)
  have hf : ContinuousOn f (Icc 0 T) :=
    ((continuousOn_finsetSum _ fun i _ => hp i).add hB).add hF
  apply exists_spatialMollifierJet_trajectory hT n x hf h₀
  intro t ht
  simpa only [f,regularised_top_apply,map_add] using h t ht

end SymmetricSlabCoefficients

end ChaplyginBlowup
