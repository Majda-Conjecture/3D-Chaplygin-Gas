import ChaplyginBlowup.AcousticEnergyProjection
import ChaplyginBlowup.AcousticSmoothNorms

/-! The actual spatial pressure and gradient representatives determine
the original joint kinetic norm at the observed closed time. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

/-- No time integration enters the observation of the pressure-gradient
norm. It is the original Hilbert norm of the paired representatives. -/
theorem kinetic_norm_eq_of_spatial_representatives (U : Variables ℝ) (t : ℝ)
    (P : ScalarL2) (Q : SpatialL2)
    (hP : (fun x => U.p (t,x)) =ᵐ[volume] P) (hQ : (fun x => U.q (t,x)) =ᵐ[volume] Q) :
    eLpNorm (fun x => U.kinetic (t,x)) 2 volume = ‖acousticScalarInsert P+acousticVectorInsert Q‖ₑ := by
  rw [← U.kineticPair_l2 volume t,Lp.enorm_def]
  apply eLpNorm_congr_ae
  filter_upwards [hP,hQ,Lp.coeFn_add (acousticScalarInsert P) (acousticVectorInsert Q),
    acousticScalarInsert_ae P,acousticVectorInsert_ae Q] with x hp hq ha hs hv
  change energyPairMap (U.p (t,x),U.q (t,x)) = (acousticScalarInsert P+acousticVectorInsert Q) x
  rw [hp,hq,ha,Pi.add_apply,hs,hv,← map_add]
  simp only [Prod.mk_add_mk,add_zero,zero_add]

/-- Physical pressure and gradient convergence give convergence of the
same kinetic observation without separating the two source norms. -/
theorem kinetic_norm_tendsto_of_spatial_representatives (U : Variables ℝ) (V : ℕ → Variables ℝ) (t : ℝ)
    (P : ScalarL2) (Q : SpatialL2) (P' : ℕ → ScalarL2) (Q' : ℕ → SpatialL2)
    (hP : (fun x => U.p (t,x)) =ᵐ[volume] P) (hQ : (fun x => U.q (t,x)) =ᵐ[volume] Q)
    (hP' : ∀ n, (fun x => (V n).p (t,x)) =ᵐ[volume] P' n)
    (hQ' : ∀ n, (fun x => (V n).q (t,x)) =ᵐ[volume] Q' n)
    (hPL : Tendsto P' atTop (𝓝 P)) (hQL : Tendsto Q' atTop (𝓝 Q)) :
    Tendsto (fun n => eLpNorm (fun x => (V n).kinetic (t,x)) 2 volume) atTop
      (𝓝 (eLpNorm (fun x => U.kinetic (t,x)) 2 volume)) := by
  rw [kinetic_norm_eq_of_spatial_representatives U t P Q hP hQ]
  have h : Tendsto (fun n => acousticScalarInsert (P' n)+acousticVectorInsert (Q' n)) atTop
      (𝓝 (acousticScalarInsert P+acousticVectorInsert Q)) :=
    ((acousticScalarInsert.continuous.tendsto P).comp hPL).add
      ((acousticVectorInsert.continuous.tendsto Q).comp hQL)
  exact h.enorm.congr fun n => (kinetic_norm_eq_of_spatial_representatives (V n) t (P' n) (Q' n) (hP' n) (hQ' n)).symm

end ChaplyginBlowup.Acoustic
