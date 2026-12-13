import ChaplyginBlowup.PiolaCoefficientPerturbationSpatialSlices
import ChaplyginBlowup.PiolaCoefficientPerturbationJets
import ChaplyginBlowup.PiolaLabelNormBounds
import ChaplyginBlowup.LagrangianCoefficientSmoothness

/-! The coefficient representatives used in the fixed variational
equation are built from the actual flow differential and mass. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 23000000 in
theorem exists_piolaActualCoefficient_budget_of_spatialSlices :
    ∃ K : ℝ, 0 < K ∧
    ∀ {T : ℝ} {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ},
    (∀ z ∈ (slabInterior T : Set SpaceTime), 0 < lagrangianMass X ρ z) →
    let F := velocityJacobian X
    let w := lagrangianMass X ρ
    let J := velocityJacobian v ∘ flowLift X
    let k := b ∘ flowLift X
    let A (z : SpaceTime) := spatialOperatorEntries (massScaledFlowJacobian X ρ z-1)
    let L (z : SpaceTime) := spatialOperatorEntries (J z-(J z).adjoint+k z • 1)
    let G (z : SpaceTime) := piolaKinetic (w z) (F z)
    let D (z : SpaceTime) := piolaVelocityCoefficient (w z) (F z) (J z) (k z)
    let dj (C : SpaceTime → Space →L[ℝ] Space) (l : List Space) :=
      orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) C
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => A (t,x))) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => L (t,x))) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => G (t,x))) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => D (t,x))) →
    (∀ l, ContDiffOn ℝ 1 (dj G l) (slabInterior T)) →
    (∀ l, ContDiffOn ℝ 1 (dj D l) (slabInterior T)) →
    ∀ {r m : ℕ}, 4 ≤ r → r ≤ m → ∀ {B₀ B₁ : ℝ}, 0 < B₀ →
    (∀ᵐ t ∂timeMeasure T,
      let h (s : ℕ) (B : ℝ) := ∀ I : List (Fin 3), I.length ≤ s →
        let a := orderedDerivative (I.map axis) (fun x => A (t,x))
        let d := orderedDerivative (I.map axis) (fun x => L (t,x))
        MemLp a 2 (volume : Measure Space) ∧ MemLp d 2 (volume : Measure Space) ∧
          lpNorm a 2 volume ≤ B ∧ lpNorm d 2 volume ≤ B
      h r B₀ ∧ h m B₁) →
    ∀ (G' D' : List Space → SpaceTime → Space →L[ℝ] Space),
    (∀ l, EqOn (G' l) (dj G l) (slabInterior T : Set SpaceTime)) →
    (∀ l, EqOn (D' l) (dj D l) (slabInterior T : Set SpaceTime)) →
    let L₀ := K*((2:ℝ)^r*B₀+1)^2*B₀
    let L₁ := K*((2:ℝ)^m*B₀+1)^2*B₁
    ∀ C ∈ ({G',D'} : Set (List Space → SpaceTime → Space →L[ℝ] Space)),
      ∃ C₀ : List Space → SpaceTime → Space →L[ℝ] Space,
        let a (t : ℝ) (j : List Space) (x : Space) := spatialOperatorEntries (C₀ j (t,x))
        ∀ᵐ t ∂timeMeasure T,
          (∀ j ≠ [], ∀ x, C₀ j (t,x) = C j (t,x)) ∧
          (∀ j, ContDiff ℝ ∞ (a t j)) ∧
          (∀ j (e : Space) x, fderiv ℝ (a t j) x e = a t (e::j) x) ∧
          (∀ j : List Space, j.length ≤ m → MemLp (a t j) 2 (volume : Measure Space)) ∧
          (∀ I : List (Fin 3), I.length ≤ r → lpNorm (a t (I.map axis)) 2 volume ≤ L₀) ∧
          ∀ I : List (Fin 3), I.length ≤ m → lpNorm (a t (I.map axis)) 2 volume ≤ L₁ := by
  obtain ⟨C_G,hC_G,hGram⟩ := exists_piolaGram_wordLp_bound
  obtain ⟨C_D,hC_D,hDrift⟩ := exists_piolaDrift_wordLp_bound
  let K := C_G+C_D+1
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K,hK,?_⟩
  intro T X v ρ b hw F w J k A L G D dj hAs hLs hGs hDs hGw hDw
    r m hr hrm B₀ B₁ hB₀ hScale G' D' hG' hD' L₀ L₁
  have hBudget := hScale.and (ae_timeInterior T)
  have hBounds : ∀ᵐ t ∂timeMeasure T, ∀ C ∈ ({(G,1),(D,0)} :
      Set ((SpaceTime → Space →L[ℝ] Space) × (Space →L[ℝ] Space))),
      let a (x : Space) := spatialOperatorEntries (C.1 (t,x)-C.2)
      (∀ I : List (Fin 3), I.length ≤ m →
        MemLp (orderedDerivative (I.map axis) a) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (I.map axis) a) 2 volume ≤ L₁) ∧
      ∀ I : List (Fin 3), I.length ≤ r →
        lpNorm (orderedDerivative (I.map axis) a) 2 volume ≤ L₀ := by
    filter_upwards [hBudget] with t ht
    rcases ht with ⟨⟨hLo,hHi⟩,ht⟩
    have hw' (x : Space) : 0 ≤ w (t,x) := (hw (t,x) ⟨ht,mem_univ x⟩).le
    have hn := hAs t ht
    have hd := hLs t ht
    let g (x : Space) := spatialOperatorEntries (G (t,x)-1)
    let d (x : Space) := spatialOperatorEntries (D (t,x))
    have hBound (s : ℕ) (hrs : r ≤ s) (B : ℝ)
        (hR : ∀ I : List (Fin 3), I.length ≤ s →
          let a := orderedDerivative (I.map axis) (fun x => A (t,x))
          let d := orderedDerivative (I.map axis) (fun x => L (t,x))
          MemLp a 2 (volume : Measure Space) ∧ MemLp d 2 (volume : Measure Space) ∧
            lpNorm a 2 volume ≤ B ∧ lpNorm d 2 volume ≤ B) :
        ∀ I : List (Fin 3), I.length ≤ s →
          let W := K*((2:ℝ)^s*B₀+1)^2*B
          let gI := orderedDerivative (I.map axis) g
          let dI := orderedDerivative (I.map axis) d
          MemLp gI 2 (volume : Measure Space) ∧ MemLp dI 2 (volume : Measure Space) ∧
            lpNorm gI 2 volume ≤ W ∧ lpNorm dI 2 volume ≤ W := by
      intro I hI W gI dI
      have hB : 0 ≤ B := lpNorm_nonneg.trans ((hR [] (by simp)).2.2.1)
      have hG₁ := hGram (fun x => F (t,x)) (fun x => w (t,x)) hw' hn hr hrs hB₀
        (fun j hj => ⟨(hLo j hj).1,(hLo j hj).2.2.1⟩)
        (fun j hj => ⟨(hR j hj).1,(hR j hj).2.2.1⟩) I hI
      have hD₁ := hDrift (fun x => F (t,x)) (fun x => J (t,x)) (fun x => w (t,x))
        (fun x => k (t,x)) hw' hn hd hr hrs hB₀ hLo hR I hI
      let Q := (2:ℝ)^s*B₀+1
      have hQ : 1 ≤ Q := le_add_of_nonneg_left (by positivity)
      have hQ' : Q ≤ Q^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hQ) (by positivity : 0 ≤ Q)]
      have hG_K : C_G ≤ K := by dsimp only [K]; linarith
      have hD_K : C_D ≤ K := by dsimp only [K]; linarith
      exact ⟨hG₁.1,hD₁.1,hG₁.2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul hG_K hQ' (zero_le_one.trans hQ) hK.le) hB),
        hD₁.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD_K (sq_nonneg Q)) hB)⟩
    have hM := hBound m hrm B₁ hHi
    have hR := hBound r le_rfl B₀ hLo
    intro C hC
    simp only [mem_insert_iff,mem_singleton_iff] at hC
    rcases hC with rfl | rfl
    · exact ⟨fun I hI => ⟨(hM I hI).1,(hM I hI).2.2.1⟩,fun I hI => (hR I hI).2.2.1⟩
    · simpa only [sub_zero] using
        (show (∀ I : List (Fin 3), I.length ≤ m →
          MemLp (orderedDerivative (I.map axis) d) 2 (volume : Measure Space) ∧
          lpNorm (orderedDerivative (I.map axis) d) 2 volume ≤ L₁) ∧
          (∀ I : List (Fin 3), I.length ≤ r →
          lpNorm (orderedDerivative (I.map axis) d) 2 volume ≤ L₀) from
          ⟨fun I hI => ⟨(hM I hI).2.1,(hM I hI).2.2.2⟩,fun I hI => (hR I hI).2.2.2⟩)
  intro C hC
  simp only [mem_insert_iff,mem_singleton_iff] at hC
  rcases hC with hCG | hCD
  · subst C
    exact exists_piolaCoefficientPerturbation_jets_of_spatialSlices 1 hGs hGw G' hG'
      (hBounds.mono (fun _ ht => ht (G,1) (by simp)))
  · subst C
    exact exists_piolaCoefficientPerturbation_jets_of_spatialSlices 0 hDs hDw D' hD'
      (hBounds.mono (fun _ ht => ht (D,0) (by simp)))

end ChaplyginBlowup.Acoustic
