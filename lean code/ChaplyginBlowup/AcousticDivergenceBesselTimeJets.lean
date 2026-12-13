import ChaplyginBlowup.AcousticBesselAdvectionTimeJets
import ChaplyginBlowup.BesselDoubleGainTraceJets

/-! The divergence Bessel remainder in the regular Jacobi source
gains one spatial order in the original time-slice spaces. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Sobolev

open Acoustic TimeSobolev

private theorem exists_besselAdvectionCorrection_timeJets {T : ℝ} (m : ℕ) (k : Fin 3)
    (v : ℝ → Fin 3 → Space → ℂ) (hv : ∀ t j, boundedSobolevCoefficient 3 (v t j))
    (hs : ∀ t j, ContDiff ℝ ∞ (v t j))
    (I J : List (Fin 3)) (hI : I.length ≤ 3) (hJ : J.length ≤ 3)
    (b : List (Fin 3) → Fin 3 → List Space → ℝ)
    (hb : ∀ L : List (Fin 3), L.length ≤ 3 → ∀ t j l x,
      ‖orderedDerivative l (spatialCoefficientJet L (v t j)) x‖ ≤ b L j l)
    (hm : ∀ L : List (Fin 3), L.length ≤ 3 → ∀ j l,
      AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (spatialCoefficientJet L (v z.1 j)) z.2)
        ((timeMeasure T).prod (volume : Measure Space)))
    (U : Fin 3 → List Space → TimeL2 T SpatialL2)
    (hU : ∀ j, HasTimeL2SpatialWeakDerivativesTo m (U j)) :
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, V [] t =
        besselGradientL2 k (besselAdvectionProductL2 (v t) (hv t) I hI (fun j => U j [] t))-
          besselL2 (besselAdvectionProductL2 (v t) (hv t) J hJ (fun j => U j [] t))) ∧
      HasTimeL2SpatialWeakDerivativesTo (m+1) V := by
  obtain ⟨P,hP,hPd⟩ := exists_besselAdvectionProduct_timeJets m v hv hs I hI
    (b I) (fun j t l x => hb I hI t j l x) (hm I hI) U hU
  obtain ⟨Q,hQ,hQd⟩ := exists_besselAdvectionProduct_timeJets m v hv hs J hJ
    (b J) (fun j t l x => hb J hJ t j l x) (hm J hJ) U hU
  obtain ⟨V,hV,hD⟩ := exists_timeJets_besselGradient_sub_bessel m k P Q hPd hQd
  refine ⟨V,?_,hD⟩
  filter_upwards [hV,hP,hQ] with t hv₀ hp hq
  rw [hv₀,hp,hq]

set_option maxHeartbeats 41000000 in
theorem exists_divergenceBesselRemainder_timeJets {T : ℝ} (m : ℕ)
    (v : ℝ → Fin 3 → Space → ℂ) (hv : ∀ t j, boundedSobolevCoefficient 3 (v t j))
    (hvs : ∀ t j, ContDiff ℝ ∞ (v t j))
    (b : List (Fin 3) → Fin 3 → List Space → ℝ)
    (hb : ∀ I : List (Fin 3), I.length ≤ 3 → ∀ t j l x,
      ‖orderedDerivative l (spatialCoefficientJet I (v t j)) x‖ ≤ b I j l)
    (hm : ∀ I : List (Fin 3), I.length ≤ 3 → ∀ j l,
      AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (spatialCoefficientJet I (v z.1 j)) z.2)
        ((timeMeasure T).prod (volume : Measure Space)))
    (Y : List Space → TimeL2 T SpatialL2) (Q F : Fin 3 → List Space → TimeL2 T SpatialL2)
    (hY : HasTimeL2SpatialWeakDerivativesTo m Y)
    (hQ : ∀ j, HasTimeL2SpatialWeakDerivativesTo m (Q j))
    (hF : ∀ j, HasTimeL2SpatialWeakDerivativesTo m (F j)) :
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, V [] t = divergenceBesselRemainderL2 (v t) (hv t)
        (Y [] t) (fun k => Q k [] t) (fun k => F k [] t)) ∧
      HasTimeL2SpatialWeakDerivativesTo (m+1) V := by
  let τ := timeMeasure T
  let G (k j : Fin 3) (l : List Space) := (besselGradientL2 j).compLpL 2 τ (Q k l)
  let H (i k j : Fin 3) (l : List Space) := (besselHessianL2 j i).compLpL 2 τ (Q k l)
  have hG (k j : Fin 3) : HasTimeL2SpatialWeakDerivativesTo m (G k j) :=
    (hQ k).map _ (fun _ _ _ h => besselGradientL2_preserves_weakDerivative h j)
  have hH (i k j : Fin 3) : HasTimeL2SpatialWeakDerivativesTo m (H i k j) :=
    (hQ k).map _ (fun _ _ _ h => besselHessianL2_preserves_weakDerivative h j i)
  choose A hA₀ hA using fun i k : Fin 3 =>
    exists_besselAdvectionCorrection_timeJets m k v hv hvs [i] [i,k] (by simp) (by simp)
      b hb hm (H i k) (hH i k)
  choose B hB₀ hB using fun i k : Fin 3 =>
    exists_besselAdvectionCorrection_timeJets m k v hv hvs [i,i] [i,i,k] (by simp) (by simp)
      b hb hm (G k) (hG k)
  choose P _ hP₀ hP using fun i j : Fin 3 =>
    exists_complexCoefficient_timeJets m
      (fun t => spatialCoefficientJet [i] (v t j)) (fun t => spatialCoefficientJet_contDiff (hvs t j) [i])
      (b [i] j) (fun t l x => hb [i] (by simp) t j l x) (hm [i] (by simp) j) (Q i) (hQ i)
  choose S _ hS₀ hS using fun i j : Fin 3 =>
    exists_complexCoefficient_timeJets m
      (fun t => spatialCoefficientJet [i,j] (v t j)) (fun t => spatialCoefficientJet_contDiff (hvs t j) [i,j])
      (b [i,j] j) (fun t l x => hb [i,j] (by simp) t j l x) (hm [i,j] (by simp) j) (Q i) (hQ i)
  choose C hC₀ hC using fun i j : Fin 3 =>
    exists_timeJets_besselGradient_sub_bessel m j (P i j) (S i j) (hP i j) (hS i j)
  choose J hJ₀ hJ _ using fun i : Fin 3 => exists_besselGradient_timeL2Jets m i (F i) (hF i)
  obtain ⟨YB,hYB₀,hYB,_⟩ := exists_besselL2_timeL2Jets m Y hY
  let E (i k : Fin 3) := A i k+A i k+B i k
  let Eₛ (l : List Space) := ∑ i,∑ k,E i k l
  let Cₛ (l : List Space) := ∑ i,∑ j,C i j l
  let Jₛ (l : List Space) := ∑ i,J i l
  let V := YB-Eₛ-Cₛ+Jₛ
  have hE (i k : Fin 3) : HasTimeL2SpatialWeakDerivativesTo (m+1) (E i k) :=
    ((hA i k).add (hA i k)).add (hB i k)
  have hSum (D : Fin 3 → Fin 3 → List Space → TimeL2 T SpatialL2)
      (hD : ∀ i k, HasTimeL2SpatialWeakDerivativesTo (m+1) (D i k)) :
      HasTimeL2SpatialWeakDerivativesTo (m+1) (fun l => ∑ i,∑ k,D i k l) :=
    HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ (fun i l => ∑ k,D i k l)
      (fun i _ => HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ (D i) (fun k _ => hD i k))
  have hJₛ : HasTimeL2SpatialWeakDerivativesTo (m+1) Jₛ :=
    HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ J (fun i _ => hJ i)
  refine ⟨V,?_,(((hYB.mono (by omega)).sub (hSum E hE)).sub (hSum C hC)).add hJₛ⟩
  have hSum₀ (D : Fin 3 → Fin 3 → List Space → TimeL2 T SpatialL2) :
      ∀ᵐ t ∂τ, (∑ i,∑ k,D i k []) t = ∑ i,∑ k,D i k [] t := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => ∑ k,D i k []),
      ae_all_iff.mpr (fun i => Lp.coeFn_fun_finsetSum Finset.univ (fun k => D i k []))] with t h₁ h₂
    rw [show (∑ i,∑ k,D i k []) t = ∑ i,(∑ k,D i k []) t from h₁]
    exact Finset.sum_congr rfl fun i _ => h₂ i
  have hE₀ (i k : Fin 3) : ∀ᵐ t ∂τ, E i k [] t = A i k [] t+A i k [] t+B i k [] t := by
    filter_upwards [Lp.coeFn_add (A i k []) (A i k []),
      Lp.coeFn_add (A i k []+A i k []) (B i k [])] with t h₁ h₂
    rw [show E i k [] t = (A i k []+A i k []) t+B i k [] t from h₂,
      show (A i k []+A i k []) t = A i k [] t+A i k [] t from h₁]
  have hJb (i : Fin 3) : ∀ᵐ t ∂τ, (J i []) t = besselGradientL2 i (F i [] t) := by
    rw [hJ₀ i]
    exact (besselGradientL2 i).coeFn_compLpL _
  have hYb : ∀ᵐ t ∂τ, (YB []) t = besselL2 (Y [] t) := by
    rw [hYB₀]
    exact besselL2.coeFn_compLpL _
  have hGb (k j : Fin 3) : ∀ᵐ t ∂τ, G k j [] t = besselGradientL2 j (Q k [] t) :=
    (besselGradientL2 j).coeFn_compLpL _
  have hHb (i k j : Fin 3) : ∀ᵐ t ∂τ, H i k j [] t = besselHessianL2 j i (Q k [] t) :=
    (besselHessianL2 j i).coeFn_compLpL _
  filter_upwards [Lp.coeFn_add (YB []-Eₛ []-Cₛ []) (Jₛ []),Lp.coeFn_sub (YB []-Eₛ []) (Cₛ []),
    Lp.coeFn_sub (YB []) (Eₛ []),hSum₀ E,hSum₀ C,Lp.coeFn_fun_finsetSum Finset.univ (fun i => J i []),
    hYb,ae_all_iff.mpr hJb,ae_all_iff.mpr (fun i => ae_all_iff.mpr (hE₀ i)),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hA₀ i)),ae_all_iff.mpr (fun i => ae_all_iff.mpr (hB₀ i)),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hC₀ i)),ae_all_iff.mpr (fun i => ae_all_iff.mpr (hP₀ i)),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hS₀ i)),ae_all_iff.mpr (fun k => ae_all_iff.mpr (hGb k)),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun k => ae_all_iff.mpr (hHb i k)))]
    with t h₀ h₁ h₂ hEs hCs hJs hy hj he ha hb' hc hp hs hg hh
  change (YB []-Eₛ []-Cₛ []+Jₛ []) t = _
  rw [show (YB []-Eₛ []-Cₛ []+Jₛ []) t = (YB []-Eₛ []-Cₛ []) t+(Jₛ []) t from h₀,
    show (YB []-Eₛ []-Cₛ []) t = (YB []-Eₛ []) t-(Cₛ []) t from h₁,
    show (YB []-Eₛ []) t = YB [] t-(Eₛ []) t from h₂]
  simp only [divergenceBesselRemainderL2,Eₛ,Cₛ,Jₛ,hEs,hCs,hJs,hy,hj,he,ha,hb',hc,hp,hs,hg,hh,
    scalarCoefficientL2,spatialCoefficientJet,orderedDerivative,two_smul]

end ChaplyginBlowup.Sobolev
