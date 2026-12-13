import ChaplyginBlowup.CoherentSpatialTraceJets
import ChaplyginBlowup.AcousticBesselTraceEndpoint
import ChaplyginBlowup.PhysicalMassProjection

/-! A physical slice determines the same closed Sobolev traces at each
available order, including the two endpoints. -/

noncomputable section

open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem closedSpatialTraceWords_agree_at_finite_order {T : ℝ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A B : List Space → Trace T (HilbertSpatialL2 E)) (f : SpaceTime → E) (n : ℕ)
    (hA : ∀ t, HasSpatialWeakDerivativesTo n (fun l => A l t))
    (hB : ∀ t, HasSpatialWeakDerivativesTo n (fun l => B l t))
    (hA₀ : ∀ (t : Icc (0:ℝ) T), (t:ℝ) ∈ Ioo 0 T →
      (A [] t : Space → E) =ᵐ[volume] fun x => f (t,x))
    (hB₀ : ∀ (t : Icc (0:ℝ) T), (t:ℝ) ∈ Ioo 0 T →
      (B [] t : Space → E) =ᵐ[volume] fun x => f (t,x)) :
    ∀ l : List Space, l.length ≤ n → A l = B l := by
  have hBase : A [] = B [] := by
    apply traceToLp_injective_of_pos hT
    apply Lp.ext
    filter_upwards [traceToLp_ae hT.le (A []),traceToLp_ae hT.le (B []),ae_timeInterior T] with t hAt hBt ht
    let s : Icc (0:ℝ) T := ⟨t,Ioo_subset_Icc_self ht⟩
    have h : A [] s = B [] s := Lp.ext ((hA₀ s ht).trans (hB₀ s ht).symm)
    have hs : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
    change traceToLp hT.le (A []) t = A [] (projIcc 0 T hT.le t) at hAt
    change traceToLp hT.le (B []) t = B [] (projIcc 0 T hT.le t) at hBt
    rw [hs] at hAt hBt
    exact hAt.trans (h.trans hBt.symm)
  intro l hl
  apply ContinuousMap.ext
  intro t
  have ht : A [] t = B [] t := congrArg (fun U : Trace T (HilbertSpatialL2 E) => U t) hBase
  exact (hA t).eq_of_base (hB t) ht l hl hl


theorem closedSpatialTraceJets_eq_of_interiorRepresentative {T : ℝ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A B : List Space → Trace T (HilbertSpatialL2 E)) (f : SpaceTime → E)
    (hA : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => A l t))
    (hB : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => B l t))
    (hA₀ : ∀ (t : Icc (0:ℝ) T), (t:ℝ) ∈ Ioo 0 T →
      (A [] t : Space → E) =ᵐ[volume] fun x => f (t,x))
    (hB₀ : ∀ (t : Icc (0:ℝ) T), (t:ℝ) ∈ Ioo 0 T →
      (B [] t : Space → E) =ᵐ[volume] fun x => f (t,x)) : A = B := by
  funext l
  exact closedSpatialTraceWords_agree_at_finite_order hT A B f l.length
    (hA l.length) (hB l.length) hA₀ hB₀ l le_rfl

end ChaplyginBlowup.Acoustic
