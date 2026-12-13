import ChaplyginBlowup.AcousticJacobiRegularTimeL2
import ChaplyginBlowup.FiniteAcousticBesselRemainder

/-! Construct the genuine L² time representatives of the two acoustic
remainders and the regular Jacobi source. The membership statements
consume only bounded finite jets of the velocity. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Sobolev

open TimeSobolev

local notation "L²" => SpatialL2

private theorem memLp_continuousLinearMap_onSlab {T : ℝ} (L : L² →L[ℝ] L²)
    {F : ℝ → L²} (hF : MemLp F 2 (timeMeasure T)) :
    MemLp (fun t => L (F t)) 2 (timeMeasure T) :=
  L.lipschitz.comp_memLp L.map_zero hF

variable {T : ℝ} (v : ℝ → Fin 3 → Space → ℂ)
  (hv : ∀ t, BoundedBesselCoefficientWords (v t))
  (hV : ∀ (I : List (Fin 3)), I.length ≤ 3 → ∀ j,
    MemLp (fun z : ℝ × Space => spatialCoefficientJet I (v z.1 j) z.2)
      ⊤ ((timeMeasure T).prod (volume : Measure Space)))

include hV in
private theorem memLp_finiteBesselTransportProduct_onSlab (I : List (Fin 3)) (hI : I.length ≤ 3)
    {G : ℝ → Fin 3 → L²} (hG : ∀ j, MemLp (fun t => G t j) 2 (timeMeasure T)) :
    MemLp (fun t => finiteBesselTransportProduct (hv t) I hI (G t)) 2 (timeMeasure T) := by
  unfold finiteBesselTransportProduct
  exact memLp_finsetSum Finset.univ fun j _ => memLp_scalarCoefficientL2_onSlab
    (fun t => spatialCoefficientJet I (v t j)) (hV I hI j) (fun t => (hv t j I hI)) (hG j)

include hV in
private theorem memLp_finiteGradientBesselRemainderL2_onSlab
    {z r : ℝ → L²} {q : Fin 3 → ℝ → L²} (hz : MemLp z 2 (timeMeasure T))
    (hr : MemLp r 2 (timeMeasure T)) (hq : ∀ i, MemLp (q i) 2 (timeMeasure T)) (d : Fin 3) :
    MemLp (fun t => finiteGradientBesselRemainderL2 (hv t) (z t) (r t) (fun j => q j t) d)
      2 (timeMeasure T) := by
  have hG (j : Fin 3) := memLp_continuousLinearMap_onSlab (besselGradientL2 j) hz
  have hH (i j : Fin 3) := memLp_continuousLinearMap_onSlab (besselHessianL2 j i) hz
  have hFirst (i : Fin 3) := memLp_finiteBesselTransportProduct_onSlab v hv hV [i] (by simp) hG
  have hSecond (i : Fin 3) := memLp_finiteBesselTransportProduct_onSlab v hv hV [i] (by simp) (hH i)
  have hThird (i : Fin 3) := memLp_finiteBesselTransportProduct_onSlab v hv hV [i,i] (by simp) hG
  unfold finiteGradientBesselRemainderL2
  dsimp only
  exact ((memLp_continuousLinearMap_onSlab besselL2 (hq d)).sub (hFirst d)).add
    (memLp_continuousLinearMap_onSlab (besselGradientL2 d) (hr.sub (memLp_finsetSum Finset.univ
      (fun i _ => ((hSecond i).const_smul (2:ℂ)).add (hThird i)))))

include hV in
private theorem memLp_finiteDivergenceBesselRemainderL2_onSlab
    {y : ℝ → L²} {q H : Fin 3 → ℝ → L²} (hy : MemLp y 2 (timeMeasure T))
    (hq : ∀ i, MemLp (q i) 2 (timeMeasure T)) (hH : ∀ i, MemLp (H i) 2 (timeMeasure T)) :
    MemLp (fun t => finiteDivergenceBesselRemainderL2 (hv t) (y t) (fun j => q j t) (fun j => H j t))
      2 (timeMeasure T) := by
  have hG (k j : Fin 3) := memLp_continuousLinearMap_onSlab (besselGradientL2 j) (hq k)
  have hB (i k j : Fin 3) := memLp_continuousLinearMap_onSlab (besselHessianL2 j i) (hq k)
  have hA (J : List (Fin 3)) (hJ : J.length ≤ 3) (i k : Fin 3) :=
    memLp_finiteBesselTransportProduct_onSlab v hv hV J hJ (hB i k)
  have hC (J : List (Fin 3)) (hJ : J.length ≤ 3) (k : Fin 3) :=
    memLp_finiteBesselTransportProduct_onSlab v hv hV J hJ (hG k)
  have hM₁ (i j : Fin 3) := memLp_scalarCoefficientL2_onSlab
    (fun t => spatialCoefficientJet [i] (v t j)) (hV [i] (by simp) j)
    (fun t => (hv t j [i] (by simp))) (hq i)
  have hM₂ (i j : Fin 3) := memLp_scalarCoefficientL2_onSlab
    (fun t => spatialCoefficientJet [i,j] (v t j)) (hV [i,j] (by simp) j)
    (fun t => (hv t j [i,j] (by simp))) (hq i)
  unfold finiteDivergenceBesselRemainderL2
  dsimp only
  apply MemLp.add
  · apply MemLp.sub
    · apply (memLp_continuousLinearMap_onSlab besselL2 hy).sub
      apply memLp_finsetSum
      intro i _
      apply memLp_finsetSum
      intro k _
      exact (((memLp_continuousLinearMap_onSlab (besselGradientL2 k) (hA [i] (by simp) i k)).sub
        (memLp_continuousLinearMap_onSlab besselL2 (hA [i,k] (by simp) i k))).const_smul (2:ℂ)).add
        ((memLp_continuousLinearMap_onSlab (besselGradientL2 k) (hC [i,i] (by simp) k)).sub
          (memLp_continuousLinearMap_onSlab besselL2 (hC [i,i,k] (by simp) k)))
    · apply memLp_finsetSum
      intro i _
      apply memLp_finsetSum
      intro j _
      exact (memLp_continuousLinearMap_onSlab (besselGradientL2 j) (hM₁ i j)).sub
        (memLp_continuousLinearMap_onSlab besselL2 (hM₂ i j))
  · exact memLp_finsetSum Finset.univ fun i _ =>
      memLp_continuousLinearMap_onSlab (besselGradientL2 i) (hH i)

def finiteJacobiRegularSourceL2 {w : Fin 3 → Space → ℂ}
    (h : BoundedBesselCoefficientWords w)
    {C DC : Fin 3 → Fin 3 → Space → ℂ} {g Dg : Fin 3 → Space → ℂ}
    (hC : ∀ i j, MemLp (C i j) ⊤ (volume : Measure Space))
    (hDC : ∀ i j, MemLp (DC i j) ⊤ (volume : Measure Space))
    (hg : ∀ i, MemLp (g i) ⊤ (volume : Measure Space))
    (hDg : ∀ i, MemLp (Dg i) ⊤ (volume : Measure Space))
    (z r y : L²) (q F H : Fin 3 → L²) (i : Fin 3) : L² :=
  F i - (∑ j, (scalarCoefficientL2 (hDC i j) (besselGradientL2 j z) +
    scalarCoefficientL2 (hC i j) (finiteGradientBesselRemainderL2 h z r q j))) -
    (scalarCoefficientL2 (hDg i) (besselDivergenceL2 q) +
      scalarCoefficientL2 (hg i) (finiteDivergenceBesselRemainderL2 h y q H))

include hv hV in
theorem exists_finiteJacobiRegularSource_timeL2
    (C DC : ℝ → Fin 3 → Fin 3 → Space → ℂ) (g Dg : ℝ → Fin 3 → Space → ℂ)
    (hCs : ∀ t i j, MemLp (C t i j) ⊤ (volume : Measure Space))
    (hDCs : ∀ t i j, MemLp (DC t i j) ⊤ (volume : Measure Space))
    (hgs : ∀ t i, MemLp (g t i) ⊤ (volume : Measure Space))
    (hDgs : ∀ t i, MemLp (Dg t i) ⊤ (volume : Measure Space)) :
    let μ := (timeMeasure T).prod (volume : Measure Space)
    (∀ i j, MemLp (Function.uncurry (fun t => C t i j)) ⊤ μ) →
    (∀ i j, MemLp (Function.uncurry (fun t => DC t i j)) ⊤ μ) →
    (∀ i, MemLp (Function.uncurry (fun t => g t i)) ⊤ μ) →
    (∀ i, MemLp (Function.uncurry (fun t => Dg t i)) ⊤ μ) →
    ∀ (z r y : TimeL2 T L²) (q F H : Fin 3 → TimeL2 T L²),
    ∃ G : Fin 3 → TimeL2 T L²,
      ∀ i, ∀ᵐ t ∂timeMeasure T,
        G i t = finiteJacobiRegularSourceL2 (hv t) (hCs t) (hDCs t) (hgs t) (hDgs t)
          (z t) (r t) (y t) (fun j => q j t) (fun j => F j t) (fun j => H j t) i := by
  intro μ hC hDC hg hDg z r y q F H
  let G (i : Fin 3) (t : ℝ) := finiteJacobiRegularSourceL2 (hv t)
    (hCs t) (hDCs t) (hgs t) (hDgs t) (z t) (r t) (y t) (fun j => q j t)
    (fun j => F j t) (fun j => H j t) i
  have hG (i : Fin 3) : MemLp (G i) 2 (timeMeasure T) := by
    have hX (j : Fin 3) := memLp_continuousLinearMap_onSlab (besselGradientL2 j) (Lp.memLp z)
    have hQ : MemLp (fun t => besselDivergenceL2 (fun j => q j t)) 2 (timeMeasure T) := by
      unfold besselDivergenceL2
      exact memLp_finsetSum Finset.univ fun j _ =>
        memLp_continuousLinearMap_onSlab (besselGradientL2 j) (Lp.memLp (q j))
    have hR := memLp_finiteGradientBesselRemainderL2_onSlab v hv hV (Lp.memLp z) (Lp.memLp r) (fun j => Lp.memLp (q j))
    have hS := memLp_finiteDivergenceBesselRemainderL2_onSlab v hv hV (Lp.memLp y)
      (fun j => Lp.memLp (q j)) (fun j => Lp.memLp (H j))
    unfold G finiteJacobiRegularSourceL2
    refine ((Lp.memLp (F i)).sub (memLp_finsetSum Finset.univ fun j _ => ?_)).sub ?_
    · exact (memLp_scalarCoefficientL2_onSlab (fun t => DC t i j) (hDC i j)
        (fun t => (hDCs t i j)) (hX j)).add
        (memLp_scalarCoefficientL2_onSlab (fun t => C t i j) (hC i j)
          (fun t => (hCs t i j)) (hR j))
    · exact (memLp_scalarCoefficientL2_onSlab (fun t => Dg t i) (hDg i)
        (fun t => (hDgs t i)) hQ).add
        (memLp_scalarCoefficientL2_onSlab (fun t => g t i) (hg i)
          (fun t => (hgs t i)) hS)
  exact ⟨fun i => (hG i).toLp _,fun i => (hG i).coeFn_toLp⟩

include hv hV in
/-- The actual lower terms in the conservative material balances define
jointly square-integrable time slices. -/
theorem exists_finiteAcousticMaterialRemainders_timeL2
    (Z B : TimeL2 T L²) (Q J : Fin 3 → TimeL2 T L²) :
    ∃ (R : TimeL2 T L²) (H : Fin 3 → TimeL2 T L²),
      (∀ᵐ t ∂timeMeasure T, R t = B t-∑ k, scalarCoefficientL2 (hv t k [k] (by simp)) (Z t)) ∧
      ∀ i, ∀ᵐ t ∂timeMeasure T, H i t = J i t-∑ k, scalarCoefficientL2 (hv t k [i] (by simp)) (Q k t) := by
  have hProd (i k : Fin 3) (u : TimeL2 T L²) :
      MemLp (fun t => scalarCoefficientL2 (hv t k [i] (by simp)) (u t)) 2 (timeMeasure T) :=
    memLp_scalarCoefficientL2_onSlab (fun t => spatialCoefficientJet [i] (v t k))
      (hV [i] (by simp) k) (fun t => hv t k [i] (by simp)) (Lp.memLp u)
  have hR := (Lp.memLp B).sub (memLp_finsetSum Finset.univ fun k _ => hProd k k Z)
  have hH (i : Fin 3) := (Lp.memLp (J i)).sub (memLp_finsetSum Finset.univ fun k _ => hProd i k (Q k))
  exact ⟨hR.toLp _,fun i => (hH i).toLp _,hR.coeFn_toLp,fun i => (hH i).coeFn_toLp⟩

end ChaplyginBlowup.Sobolev
