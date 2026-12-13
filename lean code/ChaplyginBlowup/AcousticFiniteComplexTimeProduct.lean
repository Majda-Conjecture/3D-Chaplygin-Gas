import ChaplyginBlowup.AcousticFiniteProducts
import ChaplyginBlowup.AcousticBesselProductTime
import ChaplyginBlowup.FiniteAcousticBesselRemainder
import ChaplyginBlowup.FiniteSpatialMultiplierTameNorm
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import ChaplyginBlowup.SpatialWordTimeControl

/-! Fixed-order products on the actual time slices, using only the
coefficient derivatives consumed by the finite Leibniz formula. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Sobolev

open Acoustic TimeSobolev

set_option maxHeartbeats 13000000 in
theorem exists_complexCoefficient_timeJets_of_finiteTrace {T C M : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (a : Icc (0:ℝ) T → Space → ℂ) (ha : ∀ t, ContDiff ℝ ∞ (a t))
    (hJets : HasContinuousBoundedSpatialDerivativesTo n a)
    (hMem : ∀ t, MemLp (a t) ⊤ (volume : Measure Space))
    (U : List Space → TimeL2 T SpatialL2) (hU : HasTimeL2SpatialWeakDerivativesTo n U)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hCap : ∀ w : List (Fin 3), w.length ≤ n → ∀ t x, ‖orderedDerivative (w.map axis) (a t) x‖ ≤ C)
    (hWord : ∀ w : List (Fin 3), w.length ≤ n → ‖U (w.map axis)‖ ≤ M) :
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, V [] t = scalarCoefficientL2 (hMem (projIcc 0 T hT t)) (U [] t)) ∧
      HasTimeL2SpatialWeakDerivativesTo n V ∧
      ∀ w : List (Fin 3), w.length ≤ n →
        ‖V (w.map axis)‖ ≤ ((2:ℝ)^w.length*(3:ℝ)^(w.length+1))*(C*M) := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  let K (t : Icc (0:ℝ) T) (x : Space) := L (a t x)
  have hK (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (K t) := L.contDiff.comp (ha t)
  have hKJets : HasContinuousBoundedSpatialDerivativesTo n K := hJets.map L ha
  obtain ⟨B,V,hB,hV,hVbase,hVprod⟩ :=
    exists_timeL2_spatialJets_of_finiteMultiplier_with_slices hT n K hK hKJets U hU
  refine ⟨V,?_,hV,?_⟩
  · filter_upwards [hVbase] with t ht
    apply Lp.ext
    filter_upwards [ht,scalarCoefficientL2_ae (hMem (projIcc 0 T hT t)) (U [] t)] with x hx hy
    exact hx.trans hy.symm
  · intro w hw
    let A (t : ℝ) (j : List Space) := B j (projIcc 0 T hT t)
    apply norm_timeL2_orderedJetProduct_le_of_operatorBound A U (V (w.map axis)) w hC hM
    · exact Eventually.of_forall fun t j hj => by
        let s := projIcc 0 T hT t
        let l := j.map axis
        have hLen : l.length ≤ n := by simpa only [l,List.length_map] using hj.trans hw
        have hDer (x : Space) : ‖orderedDerivative l (K s) x‖ ≤ C := by
          rw [show orderedDerivative l (K s) x = L (orderedDerivative l (a s) x) from
            orderedDerivative_map isOpen_univ l L (ha s).contDiffOn (mem_univ x)]
          exact (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _).trans (hCap j (hj.trans hw) s x)
        have hBound : ∀ᵐ x ∂(volume : Measure Space), ‖orderedDerivative l (K s) x‖ ≤ C :=
          Eventually.of_forall hDer
        have hSmooth := orderedDerivative_contDiffOn isOpen_univ l (hK s).contDiffOn
        have hLp := memLp_top_of_bound (contDiffOn_univ.mp hSmooth).continuous.aestronglyMeasurable C hBound
        exact spatialMultiplier_norm_le_of_ae_action hLp (B l s) (hB l hLen s) hC hBound
    · exact fun j hj => hWord j (hj.trans hw)
    · exact hVprod _ (by simpa only [List.length_map] using hw)

set_option maxHeartbeats 12000000 in
theorem exists_shiftedComplexCoefficient_timeJets_of_finiteTrace {T C M : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (a : Icc (0:ℝ) T → Space → ℂ) (ha : ∀ t, ContDiff ℝ ∞ (a t)) (I : List (Fin 3))
    (hJets : HasContinuousBoundedSpatialDerivativesTo (n+I.length) a)
    (hMem : ∀ t, MemLp (spatialCoefficientJet I (a t)) ⊤ (volume : Measure Space))
    (U : List Space → TimeL2 T SpatialL2) (hU : HasTimeL2SpatialWeakDerivativesTo n U)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hCap : ∀ w : List (Fin 3), w.length ≤ n+I.length → ∀ t x, ‖orderedDerivative (w.map axis) (a t) x‖ ≤ C)
    (hWord : ∀ w : List (Fin 3), w.length ≤ n → ‖U (w.map axis)‖ ≤ M) :
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, V [] t = scalarCoefficientL2 (hMem (projIcc 0 T hT t)) (U [] t)) ∧
      HasTimeL2SpatialWeakDerivativesTo n V ∧
      ∀ w : List (Fin 3), w.length ≤ n →
        ‖V (w.map axis)‖ ≤ ((2:ℝ)^w.length*(3:ℝ)^(w.length+1))*(C*M) := by
  let D (t : Icc (0:ℝ) T) := spatialCoefficientJet I (a t)
  have hD : HasContinuousBoundedSpatialDerivativesTo n D := by
    intro l hl
    have h := hJets (l++I.reverse.map axis) (by simpa using Nat.add_le_add_right hl I.length)
    simpa only [D,spatialCoefficientJet_eq_reverse_ordered,orderedDerivative_append_eq] using h
  have hDcap (w : List (Fin 3)) (hw : w.length ≤ n) (t : Icc (0:ℝ) T) (x : Space) :
      ‖orderedDerivative (w.map axis) (D t) x‖ ≤ C := by
    have h := hCap (w++I.reverse) (by simpa using Nat.add_le_add_right hw I.length) t x
    simpa only [D,List.map_append,orderedDerivative_append_eq,spatialCoefficientJet_eq_reverse_ordered] using h
  exact exists_complexCoefficient_timeJets_of_finiteTrace hT n D
    (fun t => spatialCoefficientJet_contDiff (ha t) I) hD hMem U hU hC hM hDcap hWord

set_option maxHeartbeats 13000000 in
theorem exists_finiteBesselTransportProduct_timeJets_of_finiteTrace {T C M : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (v : Icc (0:ℝ) T → Fin 3 → Space → ℂ) (hv : ∀ t, BoundedBesselCoefficientWords (v t))
    (hSmooth : ∀ t j, ContDiff ℝ ∞ (v t j)) (I : List (Fin 3)) (hI : I.length ≤ 3)
    (hJets : ∀ j, HasContinuousBoundedSpatialDerivativesTo (n+I.length) (fun t => v t j))
    (U : Fin 3 → List Space → TimeL2 T SpatialL2) (hU : ∀ j, HasTimeL2SpatialWeakDerivativesTo n (U j))
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hCap : ∀ j (w : List (Fin 3)), w.length ≤ n+I.length → ∀ t x,
      ‖orderedDerivative (w.map axis) (v t j) x‖ ≤ C)
    (hWord : ∀ j (w : List (Fin 3)), w.length ≤ n → ‖U j (w.map axis)‖ ≤ M) :
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, let s := projIcc 0 T hT t
        V [] t = finiteBesselTransportProduct (hv s) I hI (fun j => U j [] t)) ∧
      HasTimeL2SpatialWeakDerivativesTo n V ∧
      ∀ w : List (Fin 3), w.length ≤ n →
        ‖V (w.map axis)‖ ≤ ((2:ℝ)^w.length*(3:ℝ)^(w.length+2))*(C*M) := by
  choose W hW₀ hW hBound using fun j => exists_shiftedComplexCoefficient_timeJets_of_finiteTrace hT n
    (fun t => v t j) (fun t => hSmooth t j) I (hJets j) (fun t => (hv t j I hI))
    (U j) (hU j) hC hM (hCap j) (hWord j)
  let V (l : List Space) := ∑ j, W j l
  refine ⟨V,?_,HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ W (fun j _ => hW j),?_⟩
  · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => W j []),ae_all_iff.mpr hW₀] with t ht hSlice
    change V [] t = ∑ j, scalarCoefficientL2 (hv (projIcc 0 T hT t) j I hI) (U j [] t)
    rw [show V [] t = ∑ j,W j [] t from ht]
    exact Finset.sum_congr rfl fun j _ => hSlice j
  · intro w hw
    change ‖∑ j,W j (w.map axis)‖ ≤ _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hBound j w hw).trans_eq ?_)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,show w.length+2 = (w.length+1)+1 by omega,pow_succ]
    ring

set_option maxHeartbeats 13000000 in
theorem exists_besselAdvection_timeJets_of_finiteTrace {T C M : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (v : Icc (0:ℝ) T → Fin 3 → Space → ℂ) (hv : ∀ t j, boundedSobolevCoefficient 3 (v t j))
    (hSmooth : ∀ t j, ContDiff ℝ ∞ (v t j)) (I : List (Fin 3)) (hI : I.length ≤ 3)
    (hJets : ∀ j, HasContinuousBoundedSpatialDerivativesTo (n+I.length) (fun t => v t j))
    (U : Fin 3 → List Space → TimeL2 T SpatialL2) (hU : ∀ j, HasTimeL2SpatialWeakDerivativesTo n (U j))
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hCap : ∀ j (w : List (Fin 3)), w.length ≤ n+I.length → ∀ t x,
      ‖orderedDerivative (w.map axis) (v t j) x‖ ≤ C)
    (hWord : ∀ j (w : List (Fin 3)), w.length ≤ n → ‖U j (w.map axis)‖ ≤ M) :
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, let s := projIcc 0 T hT t
        V [] t = besselAdvectionProductL2 (v s) (hv s) I hI (fun j => U j [] t)) ∧
      HasTimeL2SpatialWeakDerivativesTo n V ∧
      ∀ w : List (Fin 3), w.length ≤ n →
        ‖V (w.map axis)‖ ≤ ((2:ℝ)^w.length*(3:ℝ)^(w.length+2))*(C*M) := by
  exact exists_finiteBesselTransportProduct_timeJets_of_finiteTrace hT n v
    (fun t j J hJ => (hv t j J hJ).2) hSmooth I hI hJets U hU hC hM hCap hWord

end ChaplyginBlowup.Sobolev
