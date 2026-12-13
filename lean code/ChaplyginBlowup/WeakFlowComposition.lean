import ChaplyginBlowup.FlowPartitionWeightedSlice
import ChaplyginBlowup.SpatialPullbackL2
import ChaplyginBlowup.SpatialWeakOrderLimit
import ChaplyginBlowup.WeakSobolevWordSupremum

/-! Transfer the tame flow composition bound to the genuine finite
spatial Sobolev derivatives. This estimate applies to the Eulerian
velocity and displacement of the same Jacobi solution. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open Sobolev (norm_coordinateJet_le_iteratedFDeriv)
open TimeSobolev (SpatialL2)

set_option maxHeartbeats 28000000 in
theorem exists_weakFlowComposition_tame :
    ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ), 3 ≤ m → ∀ (Y : Space ≃ₜ Space), ContDiff ℝ ∞ (Y : Space → Space) →
      ∀ {d J K H M : ℝ}, 0 < d → 1 ≤ J → 1 ≤ K → 0 < H → 0 ≤ M →
      (∀ x, d ≤ (fderiv ℝ (Y : Space → Space) x).det) →
      (volume : Measure Space).map Y ≤ ENNReal.ofReal J • volume →
      let W (x : Space) := Y x-x
      (∀ x, ‖fderiv ℝ (Y : Space → Space) x‖ ≤ K ∧ ‖fderiv ℝ W x‖ ≤ K) →
      (∀ j, 1 ≤ j → j ≤ m → ∀ x, ‖iteratedFDeriv ℝ j (Y : Space → Space) x‖ ≤ M^j) →
      (∀ j ≤ m-1, MemLp (iteratedFDeriv ℝ (j+1) W) 2 (volume : Measure Space)) →
      (∀ j ≤ m-1, lpNorm (iteratedFDeriv ℝ (j+1) W) 2 volume ≤ H) →
      ∀ (u v : List Space → SpatialL2), HasSpatialWeakDerivativesTo m u →
      HasSpatialWeakDerivativesTo m v →
      ((v [] : Space → Space) =ᵐ[volume] (u [] : Space → Space) ∘ Y) →
      ∀ {L U : ℝ}, 0 < L → 0 ≤ U →
      (∀ j ≤ 3, spatialWordMaximum u j ≤ L) →
      (∀ j ≤ m, spatialWordMaximum u j ≤ U) →
      let r := m-1
      let A := (max 1 ‖spatialMatrixAction‖*(3:ℝ)^r)*max 1 ‖spatialOperatorEntries‖
      let N := (univ : Finset (OrderedFinpartition m)).filter (fun c => 2 ≤ c.length)
      spatialWordMaximum v m ≤ C*L*H+
        (N.card:ℝ)*(J^(1/2:ℝ)*A^(m+1)*(2*(r:ℝ))^((r:ℝ)^2/2)*K^m)*((3:ℝ)^m*U+C*L*H) := by
  classical
  obtain ⟨C,hC,hGrad⟩ := exists_uniform_mollifiedGradient_bound (K := Space)
  refine ⟨C,hC,?_⟩
  intro m hm Y hY d J K H M hd hJ hK hH hM hdet hMap W hK₀ hYM hW hWH
    u v hu hv hv₀ L U hL hU hLo hHi r A N
  let Y₀ : Space → Space := Y
  let f (k : ℕ) := spatialMollifierJetField k [] (u [])
  let g (k : ℕ) := f k ∘ Y₀
  let μ : Measure Space := volume
  have hμ : densityMeasure (fun x => (conjugatingWeight 0 1 x)^2) = μ := by
    change (volume : Measure Space).withDensity _ = volume
    simp [conjugatingWeight]
  have hY' : ContDiff ℝ ∞ Y₀ := hY
  have hGs (k : ℕ) : ContDiff ℝ ∞ (g k) := (spatialMollifierJetField_smooth k [] (u [])).comp hY'
  have hFi (k j : ℕ) : MemLp (iteratedFDeriv ℝ j (f k)) 2 μ :=
    (spatialMollifier_iteratedFDeriv_bound k m u hu).1 j
  have hFn (k j : ℕ) (hj : j ≤ m) : lpNorm (iteratedFDeriv ℝ j (f k)) 2 μ ≤ (3:ℝ)^m*U :=
    ((spatialMollifier_iteratedFDeriv_bound k m u hu).2 j hj).trans
      (mul_le_mul (pow_le_pow_right₀ (by norm_num) hj) (hHi j hj)
        (spatialWordMaximum_nonneg u j) (by positivity))
  have hG₂ (k j : ℕ) (hj : j ≤ m) : MemLp (iteratedFDeriv ℝ j (g k)) 2 μ :=
    (weighted_lpNorm_iteratedFDeriv_comp_of_map_le hY' (spatialMollifierJetField_smooth k [] (u []))
      (zero_le_one.trans hJ) hM hMap j (fun i hi hiej => hYM i hi (hiej.trans hj))
      (fun i _ => hFi k i)).1
  have hOrderMem (k : ℕ) (l : List Space) (hl : l.length ≤ m) :
      MemLp (orderedDerivative l (g k)) 2 μ := by
    let B := ∏ i : Fin l.length, ‖l.get i‖
    have hDom (x : Space) : ‖orderedDerivative l (g k) x‖ ≤ B*‖iteratedFDeriv ℝ l.length (g k) x‖ := by
      have h := iteratedFDeriv_apply_directionWord l.length l.get (hGs k) x
      rw [List.ofFn_get] at h
      rw [← h,mul_comm]
      exact (iteratedFDeriv ℝ l.length (g k) x).le_opNorm l.get
    have hg := (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hGs k).contDiffOn)).continuous
    exact ((hG₂ k l.length hl).norm.const_smul B).mono' hg.aestronglyMeasurable
      (Eventually.of_forall hDom)
  choose V hV hVRep using fun k => exists_weakSpatialJets_of_smooth (hGs k) m (hOrderMem k)
  obtain ⟨P,_,hP⟩ := exists_spatialPullbackL2 (K := Space) Y hY hd hdet
  have hQuasi : Measure.QuasiMeasurePreserving Y₀ μ μ :=
    ⟨hY'.continuous.measurable,Measure.absolutelyContinuous_of_le_smul hMap⟩
  have hV₀ (k : ℕ) : V k [] = P (spatialMollifier k (u [])) := by
    apply Lp.ext
    have h := spatialMollifierJetField_ae k [] (u [])
    rw [spatialMollifierJet_nil] at h
    exact (hVRep k [] (by simp)).trans
      ((hP (spatialMollifier k (u []))).trans (hQuasi.ae_eq_comp h)).symm
  have hvP : v [] = P (u []) := Lp.ext (hv₀.trans (hP (u [])).symm)
  have hLimit : Tendsto (fun k => V k []) atTop (𝓝 (v [])) := by
    simp_rw [hV₀,hvP]
    exact (P.continuous.tendsto _).comp (spatialMollifier_tendsto (u []))
  let B := C*L*H+(N.card:ℝ)*(J^(1/2:ℝ)*A^(m+1)*(2*(r:ℝ))^((r:ℝ)^2/2)*K^m)*((3:ℝ)^m*U+C*L*H)
  have hTame (k : ℕ) : lpNorm (iteratedFDeriv ℝ m (g k)) 2 μ ≤ B := by
    have h := weightedComposition_iteratedFDeriv_tame
      (spatialMollifierJetField_smooth k [] (u [])) hY' (by omega : 2 ≤ m)
      (weightExponent := 0) (R := 1) (by norm_num) hJ (mul_pos hC hL) hK
      (mul_nonneg (by positivity : 0 ≤ (3:ℝ)^m) hU) hH
      (hGrad k u m hm hu hL.le hLo) (fun x => (hK₀ x).1)
    dsimp only at h
    rw [hμ] at h
    have e := (h (fun x => (hK₀ x).2) hMap (fun j hj => ⟨hFi k (j+1),hW j hj⟩)
      (fun j hj => ⟨hFn k (j+1) (by omega),hWH j hj⟩)).2
    simpa only [B,g,Y₀,N,A,r,abs_zero,zero_div,add_zero] using e
  apply Finset.sup'_le
  intro w _
  let l := (List.ofFn w).map axis
  have hl : l.length = m := by simp [l]
  apply hv.norm_le_of_base_approximation V hV hLimit l hl.le
  intro k
  have hPt (x : Space) : ‖orderedDerivative l (g k) x‖ ≤ ‖iteratedFDeriv ℝ m (g k) x‖ :=
    norm_coordinateJet_le_iteratedFDeriv (hGs k) m w x
  have hN : ‖V k l‖ = lpNorm (orderedDerivative l (g k)) 2 μ := by
    rw [Lp.norm_def,← eLpNorm_congr_ae (hVRep k l hl.le).symm,toReal_eLpNorm (hOrderMem k l hl.le).1]
  rw [hN]
  exact ((lpNorm_mono_real (hG₂ k m le_rfl).norm hPt).trans_eq
    (lpNorm_norm (hG₂ k m le_rfl).1 2)).trans (hTame k)

end ChaplyginBlowup.Acoustic
