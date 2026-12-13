import ChaplyginBlowup.SoundFriedrichsDerivativeRate
import ChaplyginBlowup.SpatialTranslationComposition

/-! Differentiating the actual mollified equation in time gives the
linearized system for the derivatives of the same solution. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

local notation "L²" => HilbertSpatialL2 AcousticFibre

def soundFriedrichsTimeJet (n : ℕ) (u : L²) (l : List Space) : L² :=
  spatialMollifierJet n l (∑ i : Fin 3, soundFriedrichsDirection n i u)

theorem soundFriedrichsTimeJet_weakDerivative (n : ℕ) (u : L²) (l : List Space) (e : Space) :
    IsSpatialWeakDerivative e (soundFriedrichsTimeJet n u l) (soundFriedrichsTimeJet n u (e::l)) :=
  spatialMollifierJet_weakDerivative n l e _

theorem soundFriedrichsTimeJet_hasDerivAt (n : ℕ) {u : ℝ → L²} {t : ℝ}
    (h : HasDerivAt u (soundFriedrichsTimeJet n (u t) []) t) (l : List Space) :
    HasDerivAt (fun s => soundFriedrichsTimeJet n (u s) l)
      (spatialMollifierJet n l
        (∑ i : Fin 3, soundFriedrichsLinearDirection n i (u t) (soundFriedrichsTimeJet n (u t) []))) t := by
  have hSum : HasDerivAt (fun s => ∑ i : Fin 3, soundFriedrichsDirection n i (u s))
      (∑ i : Fin 3, soundFriedrichsLinearDirection n i (u t) (soundFriedrichsTimeJet n (u t) [])) t :=
    HasDerivAt.fun_sum (fun i _ => soundFriedrichsDirection_hasDerivAt n i h)
  exact (spatialMollifierJet n l).hasFDerivAt.comp_hasDerivAt t hSum


/-- Differentiate the two polarization branches by the already
verified spatial product rule for the physical regularized equation. -/
def linearizedFriedrichsSpatialDirection (n : ℕ) (i : Fin 3)
    (u w : List Space → L²) (l : List Space) : L² :=
  (1/2:ℝ) • (differentiatedFriedrichsDirection n i (fun j => u j+w j) l-
    differentiatedFriedrichsDirection n i (fun j => u j-w j) l)

set_option maxHeartbeats 5500000 in
theorem spatialMollifierJet_soundFriedrichsLinear (n : ℕ) (u w : List Space → L²)
    (hu : ∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l)))
    (hw : ∀ l e, IsSpatialWeakDerivative e (w l) (w (e::l))) (l : List Space) :
    spatialMollifierJet n l (∑ i : Fin 3, soundFriedrichsLinearDirection n i (u []) (w [])) =
      spatialMollifier n (∑ i : Fin 3, linearizedFriedrichsSpatialDirection n i u w l) := by
  let U (j : List Space) := u j+w j
  let V (j : List Space) := u j-w j
  have hU (j : List Space) (e : Space) : IsSpatialWeakDerivative e (U j) (U (e::j)) :=
    (hu j e).add (hw j e)
  have hV (j : List Space) (e : Space) : IsSpatialWeakDerivative e (V j) (V (e::j)) :=
    (hu j e).sub (hw j e)
  have hSum : (∑ i : Fin 3, soundFriedrichsLinearDirection n i (u []) (w [])) =
      (1/2:ℝ) • ((∑ i : Fin 3, soundFriedrichsDirection n i (U []))-
        (∑ i : Fin 3, soundFriedrichsDirection n i (V []))) := by
    simp only [U,V,soundFriedrichsLinearDirection_eq_oddDifference,← Finset.smul_sum,Finset.sum_sub_distrib]
  rw [hSum,map_smul,map_sub,spatialMollifierJet_soundFriedrichs n U hU,
    spatialMollifierJet_soundFriedrichs n V hV]
  simp only [linearizedFriedrichsSpatialDirection,← Finset.smul_sum,Finset.sum_sub_distrib,map_smul,map_sub,U,V]

set_option maxHeartbeats 3900000 in
theorem soundFriedrichsTimeJet_hasDerivAt_wordEnergy (n : ℕ)
    {U : ℝ → List Space → L²} {t : ℝ}
    (h : HasDerivAt (fun s => U s []) (soundFriedrichsTimeJet n (U t []) []) t)
    (hu : ∀ l e, IsSpatialWeakDerivative e (U t l) (U t (e::l))) (l : List Space) :
    let W (s : ℝ) := soundFriedrichsTimeJet n (U s [])
    HasDerivAt (fun s => ‖W s l‖^2) (2*∑ i : Fin 3,
      ⟪spatialMollifier n (W t l),linearizedFriedrichsSpatialDirection n i (U t) (W t) l⟫) t := by
  intro W
  let F := ∑ i : Fin 3, linearizedFriedrichsSpatialDirection n i (U t) (W t) l
  have hD := soundFriedrichsTimeJet_hasDerivAt n h l
  rw [spatialMollifierJet_soundFriedrichsLinear n (U t) (W t) hu
    (soundFriedrichsTimeJet_weakDerivative n (U t []))] at hD
  change HasDerivAt (fun s => W s l) (spatialMollifier n F) t at hD
  have hE := HasDerivAt.inner ℝ hD hD
  let S := ∑ i : Fin 3, ⟪spatialMollifier n (W t l),
    linearizedFriedrichsSpatialDirection n i (U t) (W t) l⟫
  have hAdj : ⟪W t l,spatialMollifier n F⟫ = S := by
    rw [spatialMollifier_inner n (W t l) F,show F = _ from rfl,inner_sum]
  have hFlip : ⟪spatialMollifier n F,W t l⟫ = ⟪W t l,spatialMollifier n F⟫ :=
    real_inner_comm _ _
  have hPair : ⟪W t l,spatialMollifier n F⟫+⟪spatialMollifier n F,W t l⟫ = 2*S :=
    (congrArg₂ (· + ·) hAdj (hFlip.trans hAdj)).trans (two_mul S).symm
  simpa only [real_inner_self_eq_norm_sq,hPair] using hE

private theorem soundRestAxisL2_mollifier (n : ℕ) (i : Fin 3) (u : L²) :
    soundRestAxisL2 i (spatialMollifier n u) = spatialMollifier n (soundRestAxisL2 i u) :=
  spatialTranslationAverage_commute _ _ _ (soundRestAxisL2 i)
    (fun d u => (spatialTranslate_compLpL_eq (soundPrincipal (axis i) soundRest) d u).symm) u

set_option maxHeartbeats 4000000 in
/-- Convolution keeps the cancellation of the constant acoustic term
for the prepared data. The actual regularized time derivative
is therefore quadratic in the amplitude, at every spatial order. -/
theorem soundFriedrichsTimeJet_prepared_scaling (n : ℕ) (u : List Space → L²)
    (hu : ∀ e, IsSpatialWeakDerivative e (u []) (u [e]))
    (hRest : (∑ i : Fin 3, soundRestAxisL2 i (u [axis i])) = 0) (μ : ℝ) (l : List Space) :
    soundFriedrichsTimeJet n (spatialMollifier n (μ • u [])) l =
      μ^2 • soundFriedrichsTimeJet n (spatialMollifier n (u [])) l := by
  let J := spatialMollifier (K := AcousticFibre) n
  have hDerivative (i : Fin 3) :
      spatialMollifierDerivative n (axis i) (J (u [])) = J (J (u [axis i])) := by
    have h := (hu (axis i)).spatialTranslationAverage
      (spatialSmoothingKernel n) (spatialSmoothingKernel_smooth n).continuous (spatialSmoothingKernel_compact n)
    exact spatialMollifierDerivative_eq_of_weakDerivative n h
  have hZero : (∑ i : Fin 3, soundRestAxisL2 i (spatialMollifierDerivative n (axis i) (J (u [])))) = 0 := by
    let R (i : Fin 3) := soundRestAxisL2 i (u [axis i])
    calc
      _ = ∑ i : Fin 3, J (J (R i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hDerivative]
        exact (soundRestAxisL2_mollifier n i (J (u [axis i]))).trans
          (congrArg (fun w : L² => J w) (soundRestAxisL2_mollifier n i (u [axis i])))
      _ = J (J (∑ i : Fin 3, R i)) := by rw [map_sum,map_sum]
      _ = _ := by rw [show (∑ i : Fin 3, R i) = 0 from hRest,map_zero,map_zero]
  change spatialMollifierJet n l (∑ i : Fin 3, soundFriedrichsDirection n i (J (μ • u []))) =
    μ^2 • spatialMollifierJet n l (∑ i : Fin 3, soundFriedrichsDirection n i (J (u [])))
  rw [J.map_smul,← (spatialMollifierJet n l).map_smul]
  congr 1
  simp only [soundFriedrichsDirection_scaling,Finset.sum_add_distrib,← Finset.smul_sum,hZero,smul_zero,add_zero]

set_option maxHeartbeats 4200000 in
theorem soundRestAxisL2_sum_eq_zero_of_divergenceFree (v : Space → Space)
    (hDiv : ∀ x, divergence v x = 0) (u : Fin 3 → L²)
    (hRep : ∀ i, (u i : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (0,fderiv ℝ v x (axis i))) :
    (∑ i : Fin 3, soundRestAxisL2 i (u i)) = 0 := by
  apply Lp.ext
  have hAxes : ∀ᵐ x ∂(volume : Measure Space), ∀ i : Fin 3,
      soundRestAxisL2 i (u i) x = energyPairMap (fderiv ℝ v x (axis i) i,0) := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [(soundPrincipal (axis i) soundRest).coeFn_compLpL (u i),hRep i] with x hx hv
    change soundRestAxisL2 i (u i) x = _ at hx
    rw [hx,hv,soundPrincipal_apply]
    change acousticPrincipal (axis i) 1 0 (energyPairMap (0,fderiv ℝ v x (axis i))) = _
    rw [acousticPrincipal_apply]
    change -(⟪(0 : Space),axis i⟫) • energyPairMap (0,fderiv ℝ v x (axis i)) +
      (1:ℝ) • energyPairMap (⟪axis i,fderiv ℝ v x (axis i)⟫,(0:ℝ) • axis i) = _
    simp only [inner_zero_left,neg_zero,zero_smul,one_smul,zero_add]
    rw [real_inner_comm,Newtonian.inner_axis]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => soundRestAxisL2 i (u i)),
    Lp.coeFn_zero AcousticFibre 2 (volume : Measure Space),hAxes] with x hx hz hA
  change (∑ i : Fin 3, soundRestAxisL2 i (u i)) x = ∑ i : Fin 3, soundRestAxisL2 i (u i) x at hx
  change (∑ i : Fin 3, soundRestAxisL2 i (u i)) x = (0 : L²) x
  rw [hx,hz]
  have hh : (∑ i : Fin 3, soundRestAxisL2 i (u i) x) =
      ∑ i : Fin 3, energyPairMap (fderiv ℝ v x (axis i) i,0) :=
    Finset.sum_congr rfl (fun i _ => hA i)
  rw [hh,← map_sum]
  have he : (∑ i : Fin 3, (fderiv ℝ v x (axis i) i, (0:Space))) = 0 := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      change divergence v x = 0
      exact hDiv x
    · simp only [Prod.snd_sum,Finset.sum_const_zero]
      rfl
  simp only [he,map_zero,Pi.zero_apply]

end ChaplyginBlowup.Acoustic
