import ChaplyginBlowup.SeedFiniteHistoryStep
import ChaplyginBlowup.SeedPreparedFiniteHistoryData
import ChaplyginBlowup.SeedFiniteMeanSourceGrades

/-! Obtain the mean force at any actual step of one prepared seed.
All lower profiles agree with the completed family. The current incoming
profile is recovered by subtracting the chosen mean and transverse parts. -/
noncomputable section
open Set InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem PreparedFiniteSeedHistory.mean_source_step_spatial_grades (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X τ μ speed A Q At Qt Bn Rn P r M Mt : ℝ},
      0 < τ → 0 < μ → μ ≤ 1 → ∀ N : ℕ, k < N →
      ∀ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space) (P₂ : SoundProfile)
        (V : ℕ → SoundProfile) (K : Set Space),
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt Bn Rn P r M Mt N w φ m a P₂ V K →
      let T := τ/μ
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
      let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
      ∃ (ini before : ℕ → SoundProfile) (F L : SpaceTime → SoundState)
        (κ : SpaceTime × ℝ → Space) (U : SoundProfile) (J J' : Set Space),
        FiniteProfileConstruction T period W m ini N V ∧ FiniteProfileConstruction T period W m ini k before ∧
        (∀ j < k, V j = before j) ∧ V k = (fun e => before k e+L e.1+(κ e,0)) ∧
        (∀ x θ, V (k+1) ((0,x),θ) = U ((0,x),θ)) ∧ IsCompact J ∧ IsCompact J' ∧
        ClosedProfileStepEquations T period k W L m before κ U J J' ∧
        ContDiffOn ℝ ∞ F S ∧ ContDiffOn ℝ ∞ L S ∧ (∀ x, L (0,x) = 0) ∧
        (∀ t ∈ Icc (0:ℝ) T, ∀ x ∉ J, F (t,x) = 0) ∧
        EqOn (soundJetLinearizationWithin S W L) F S ∧
        EqOn F (fun z => -averageOf period (fun β => profileKnownForce k (m z) before (z,β)+
          (⟪m z,(before k (z,β)).fst⟫_ℝ • (profileAngleDerivative (before 1) (z,β)).fst,0))) O ∧
        (∀ j ∈ Finset.Icc 1 k, ContDiffOn ℝ ∞ (before j) (S ×ˢ (univ : Set ℝ))) ∧
        ∀ {H R : ℝ}, 1 ≤ H → 0 ≤ Bn → Bn ≤ H → 0 ≤ Rn → Rn ≤ R →
      (∀ t ∈ Ioo 0 T, ∀ β ∈ Icc 0 period,
        let U (j : ℕ) (x : Space) := before j ((t,x),β)
        let D (j : ℕ) (i : Fin 3) (x : Space) := profileSlowJet (before j) ((t,x),β) (0,axis i)
        let A (j : ℕ) (x : Space) := profileAngleDerivative (before j) ((t,x),β)
        (∀ j, 1 ≤ j → j < k →
          SpatialGevreySup (fun x => (U j x).fst) (H*μ) R ∧
          SpatialGevreySup (fun x => (U j x).snd) (H*μ^2) R ∧
          (∀ i, SpatialGevreyL2 (fun x => (D j i x).fst) (H*μ) R ∧
            SpatialGevreyL2 (fun x => (D j i x).snd) (H*μ^2) R) ∧
          (2 ≤ j → SpatialGevreyL2 (fun x => (A j x).fst) (H*μ) R ∧
            SpatialGevreyL2 (fun x => (A j x).snd) (H*μ^2) R)) ∧
        SpatialGevreySup (fun x => (U k x).fst) (H*μ) R ∧ SpatialGevreyL2 (fun x => (A 1 x).fst) (H*μ) R) →
      ∀ t ∈ Icc 0 T, SpatialGevreyL2 (fun x => (F (t,x)).fst) (C*H^3*μ^2) (2*(2*R)) ∧
        SpatialGevreyL2 (fun x => (F (t,x)).snd) (C*H^3*μ^3) (2*(2*R)) := by
  obtain ⟨C,hC,estimate⟩ := exists_closedMeanSource_spatial_grades k hk
  refine ⟨C,hC,?_⟩
  intro X τ μ speed A Q At Qt Bn Rn P r M Mt hτ hμ hunit N hkN w φ m a P₂ V K data T S O W
  obtain ⟨⟨ini,_,_,hist⟩, _, _, _, _, _, _, _, hm, _, _, _, _, _, _, _, _, _, _, _, _, _,
    normData, _, _, _, family, _⟩ := data
  obtain ⟨before,F,L,κ,U,J,J',priorHist,cur,hL,init,_,mean,form,hJ,hJ',hF,off,_,step,early,trace⟩ :=
    hist.completed_step_with_prefix k hk hkN
  have os : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have oθ : O ×ˢ (univ : Set ℝ) ⊆ S ×ˢ (univ : Set ℝ) := prod_mono os Subset.rfl
  have reg (j : ℕ) (hj : j ∈ Finset.Icc 1 k) : ContDiffOn ℝ ∞ (before j) (S ×ˢ (univ : Set ℝ)) := by
    obtain ⟨hj₁,hjk⟩ := Finset.mem_Icc.mp hj
    have vf := (family j (Finset.mem_Icc.mpr ⟨hj₁,hjk.trans hkN.le⟩)).1
    rcases hjk.lt_or_eq with lt | rfl
    · rw [← early j lt]
      exact vf
    · have lm : ContDiffOn ℝ ∞ (fun e : SpaceTime × ℝ => L e.1) (S ×ˢ (univ : Set ℝ)) :=
        hL.comp contDiff_fst.contDiffOn (fun _ he => he.1)
      have kt := step.1.prodMk (contDiffOn_const (c := (0:ℝ)))
      apply ((vf.sub kt).sub lm).congr
      intro e _
      change before j e = (V j e-(κ e,0))-L e.1
      rw [cur]
      simp only [add_sub_cancel_right]
  refine ⟨ini,before,F,L,κ,U,J,J',hist,priorHist,early,cur,trace,hJ,hJ',step,hF,hL,init,off,mean,form,reg,?_⟩
  intro H R hH hBn hBH hRn hRR lower
  exact estimate period_pos (div_pos hτ hμ) hμ.le hunit hH (hRn.trans hRR) m before F J
    hJ hF off form (hm.mono os) (fun j hj => (reg j hj).mono oθ) (fun t ht => ⟨spatialGevreySup_mono hBn hRn hBH hRR
      (normData (⟨t,Ioo_subset_Icc_self ht⟩ : Icc (0:ℝ) T)).1, lower t ht⟩)

end ChaplyginBlowup.Seed
