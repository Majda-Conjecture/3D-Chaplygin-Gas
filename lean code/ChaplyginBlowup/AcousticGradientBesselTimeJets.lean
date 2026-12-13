import ChaplyginBlowup.AcousticBesselAdvectionTimeJets
import ChaplyginBlowup.BesselGainTimeSlices
import ChaplyginBlowup.BesselDoubleGainTraceJets

/-! The gradient Bessel part of the regular Jacobi source gains one
spatial order on the actual square-integrable time slices. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Sobolev

open Acoustic TimeSobolev

set_option maxHeartbeats 27500000 in
theorem exists_gradientBesselRemainder_timeJets {T : ℝ} (m : ℕ)
    (v : ℝ → Fin 3 → Space → ℂ) (hv : ∀ t j, boundedSobolevCoefficient 3 (v t j))
    (hvSmooth : ∀ t j, ContDiff ℝ ∞ (v t j)) (d : Fin 3)
    (b : List (Fin 3) → Fin 3 → List Space → ℝ)
    (hb : ∀ I : List (Fin 3), I.length ≤ 2 → ∀ t j l x,
      ‖orderedDerivative l (spatialCoefficientJet I (v t j)) x‖ ≤ b I j l)
    (hMeas : ∀ I : List (Fin 3), I.length ≤ 2 → ∀ j l,
      AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (spatialCoefficientJet I (v z.1 j)) z.2)
        ((timeMeasure T).prod (volume : Measure Space)))
    (Z R : List Space → TimeL2 T SpatialL2) (Q : Fin 3 → List Space → TimeL2 T SpatialL2)
    (hZ : HasTimeL2SpatialWeakDerivativesTo m Z) (hR : HasTimeL2SpatialWeakDerivativesTo m R)
    (hQ : ∀ j, HasTimeL2SpatialWeakDerivativesTo m (Q j)) :
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, V [] t = gradientBesselRemainderL2 (v t) (hv t)
        (Z [] t) (R [] t) (fun j => Q j [] t) d) ∧
      HasTimeL2SpatialWeakDerivativesTo (m+1) V := by
  let τ := timeMeasure T
  let a (I : List (Fin 3)) (i : Fin 3) (t : ℝ) := spatialCoefficientJet I (v t i)
  have ha (I : List (Fin 3)) (i : Fin 3) (t : ℝ) : ContDiff ℝ ∞ (a I i t) :=
    spatialCoefficientJet_contDiff (hvSmooth t i) I
  obtain ⟨Qb,hQb,hQbd,_⟩ := exists_besselL2_timeL2Jets m (Q d) (hQ d)
  choose G hG hGd _ using fun i : Fin 3 => exists_besselGradient_timeL2Jets m i Z hZ
  let H (i j : Fin 3) (l : List Space) := (besselHessianL2 j i).compLpL 2 τ (Z l)
  have hH (i j : Fin 3) : HasTimeL2SpatialWeakDerivativesTo m (H i j) :=
    hZ.map (besselHessianL2 j i) (fun _ _ _ h => besselHessianL2_preserves_weakDerivative h j i)
  have hG₀ (i : Fin 3) : ∀ᵐ t ∂τ, G i [] t = besselGradientL2 i (Z [] t) := by
    rw [hG i]
    exact (besselGradientL2 i).coeFn_compLpL _
  have hH₀ (i j : Fin 3) : ∀ᵐ t ∂τ, H i j [] t = besselHessianL2 j i (Z [] t) :=
    (besselHessianL2 j i).coeFn_compLpL _
  obtain ⟨P,hP,hPd⟩ := exists_complexCoefficient_timeJets_sub_sum (m+1)
    (fun j => a [d] j) (fun j => ha [d] j) (b [d])
    (fun j t l x => hb [d] (by simp) t j l x) (hMeas [d] (by simp))
    G Qb hGd (hQbd.mono (by omega))
  let X (p : Fin 3 × Fin 3) := H p.1 p.2+H p.1 p.2
  have hX (p : Fin 3 × Fin 3) : HasTimeL2SpatialWeakDerivativesTo m (X p) :=
    (hH p.1 p.2).add (hH p.1 p.2)
  obtain ⟨R₁,hR₁,hR₁d⟩ := exists_complexCoefficient_timeJets_sub_sum m
    (fun p : Fin 3 × Fin 3 => a [p.1] p.2) (fun p => ha [p.1] p.2) (fun p => b [p.1] p.2)
    (fun p t l x => hb [p.1] (by simp) t p.2 l x) (fun p l => hMeas [p.1] (by simp) p.2 l)
    X R hX hR
  obtain ⟨R₂,hR₂,hR₂d⟩ := exists_complexCoefficient_timeJets_sub_sum m
    (fun p : Fin 3 × Fin 3 => a [p.1,p.1] p.2) (fun p => ha [p.1,p.1] p.2) (fun p => b [p.1,p.1] p.2)
    (fun p t l x => hb [p.1,p.1] (by simp) t p.2 l x) (fun p l => hMeas [p.1,p.1] (by simp) p.2 l)
    (fun p => G p.2) R₁ (fun p => (show HasTimeL2SpatialWeakDerivativesTo (m+1) (G p.2) from hGd p.2).mono
      (Nat.le_succ m)) hR₁d
  obtain ⟨S,hS,hSd,_⟩ := exists_besselGradient_timeL2Jets m d R₂ hR₂d
  have hS₀ : ∀ᵐ t ∂τ, S [] t = besselGradientL2 d (R₂ [] t) := by
    rw [hS]
    exact (besselGradientL2 d).coeFn_compLpL _
  have hQ₀ : ∀ᵐ t ∂τ, Qb [] t = besselL2 (Q d [] t) := by
    rw [hQb]
    exact besselL2.coeFn_compLpL _
  have hX₀ (p : Fin 3 × Fin 3) : ∀ᵐ t ∂τ, X p [] t = H p.1 p.2 [] t+H p.1 p.2 [] t :=
    Lp.coeFn_add (H p.1 p.2 []) (H p.1 p.2 [])
  have hDouble {a : Space → ℂ} (ha : MemLp a ⊤ (volume : Measure Space)) (u : SpatialL2) :
      scalarCoefficientL2 ha (u+u) = scalarCoefficientL2 ha u+scalarCoefficientL2 ha u := by
    apply Lp.ext
    let w := scalarCoefficientL2 ha u
    filter_upwards [scalarCoefficientL2_ae ha (u+u),scalarCoefficientL2_ae ha u,
      Lp.coeFn_add u u,Lp.coeFn_add w w] with x h₁ h₂ h₃ h₄
    change scalarCoefficientL2 ha (u+u) x = (w+w) x
    rw [h₁,show (u+u) x = u x+u x from h₃,show (w+w) x = w x+w x from h₄,
      show w x = a x*u x from h₂,mul_add]
  let V := P+S
  refine ⟨V,?_,HasTimeL2SpatialWeakDerivativesTo.add hPd hSd⟩
  filter_upwards [Lp.coeFn_add (P []) (S []),hP,hQ₀,hS₀,hR₁,hR₂,ae_all_iff.mpr hX₀,
    ae_all_iff.mpr hG₀,ae_all_iff.mpr (fun i => ae_all_iff.mpr (hH₀ i))]
    with t hV hp hq hs hr₁ hr₂ hx hg hh
  change (P []+S []) t = _
  rw [show (P []+S []) t = P [] t+S [] t from hV,hp,hq,hs,hr₂,hr₁]
  simp only [gradientBesselRemainderL2,besselAdvectionProductL2,Fintype.sum_prod_type,hx,hg,hh,a]
  congr 1
  congr 1
  simp only [hDouble,Finset.sum_add_distrib,two_smul]
  abel

end ChaplyginBlowup.Sobolev
