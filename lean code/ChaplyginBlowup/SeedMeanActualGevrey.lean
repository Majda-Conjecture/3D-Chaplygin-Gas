import ChaplyginBlowup.SeedMeanSmoothReadout
import ChaplyginBlowup.SeedMeanOnPreparedBase
import ChaplyginBlowup.SeedMeanPhysicalSource
import ChaplyginBlowup.SeedGevreyWordBudget
import ChaplyginBlowup.SeedMeanRadiusPolynomial

/-! The zero-Cauchy mean with its actual compact source satisfies
the slow-time bounds on the same physical solution and its time jet. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 23900000 in
theorem exists_seedMean_actualGevrey_of_compactSource_polynomial (b : ℕ) {τ r M A : ℝ}
    (hτ : 0 ≤ τ) (hr : 0 < r) (hM : 0 < M) (hA : 0 < A) :
    ∃ P : ℝ, 0 < P ∧ ∀ {R g d : ℝ}, 0 < R → 0 ≤ g → 0 ≤ d →
      ∃ Q C₀ C₁ : ℝ, 0 < Q ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
        Q ≤ P*(1+R) ∧ C₀ ≤ P*g ∧ C₁ ≤ P*(g+d)*(1+R) ∧
      ∀ {T μ : ℝ} (hT : 0 < T), 0 < μ → μ*T ≤ τ →
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        ∀ (Z : Word → Trace T Cᵇ) (V D : Word → Trace T H),
          (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
            (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
          (∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t) →
          (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[volume]
            fun x => soundPhysicalRHS l (fun j => Z j t x)) →
          (∀ l, ∃ E : I → Cᵇ, (∀ t x, E t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
            ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (E t) I t) →
          (∀ (t : I) N, gevreyPartialNorm b N r (fun l => V l t) ≤ M*μ ∧
            gevreyPartialNorm b N r (fun l => D l t) ≤ A*μ^2) →
          ∀ {K : Set Space}, IsCompact K → ∀ G : SpaceTime → AcousticFibre,
          ContDiffOn ℝ ∞ G S → (∀ t ∈ I, ∀ x ∉ K, G (t,x) = 0) →
          (∀ t : I, SpatialGevreyL2 (fun x => G (t,x)) (g*μ^2) R ∧
            SpatialGevreyL2 (fun x => soundSlabTimeJet S G 1 (t,x)) (d*μ^3) R) →
          let W (t : I) (x : Space) := soundRest+Z [] t x
          ∃ P Pt : Word → Trace T Cᵇ,
            P [] (leftEndpoint hT.le) = 0 ∧
            (∀ l t x, HasFDerivAt (P l t : Space → AcousticFibre)
              (soundSpatialDifferential (fun i => P (i::l) t x)) x) ∧
            (∀ l (t : I), HasDerivWithinAt (traceExtension hT.le (P l)) (Pt l t) I t) ∧
            (∀ (t : I) x, Pt [] t x = (∑ i, soundPrincipal (axis i) (W t x) (P [i] t x))+
              linearSoundLowerFromSpatialDerivative (fderiv ℝ (W t) x) (P [] t x)+G (t,x)) ∧
            (∀ l, ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (P l) z.1 z.2) S) ∧
            (∃ B : ℝ, 0 < B ∧ ∀ t : I, tsupport (P [] t : Space → AcousticFibre) ⊆ Metric.closedBall 0 B) ∧
            ∀ t : I, SpatialGevreyL2 (P [] t : Space → AcousticFibre) (C₀*μ) Q ∧
              SpatialGevreyL2 (Pt [] t : Space → AcousticFibre) (C₁*μ^2) Q := by
  obtain ⟨R_b,k,c,a₀,e,hR_b,hk,hc,ha₀,he,hSolveUniform⟩ :=
    exists_seedMean_on_preparedBase_uniform b hτ hr hM hA
  obtain ⟨P,hP,hBounds⟩ := exists_seedMean_radius_polynomialBounds hτ hR_b hk hc ha₀ he
  refine ⟨2*P,by positivity,?_⟩
  intro R g d hR hg hd
  let a := (6*R)⁻¹
  have ha : 0 < a := inv_pos.mpr (by positivity)
  let r₀ := min a (1/(24*R_b))*Real.exp (-k*τ)
  let ρ := r₀/4
  let C₀ := (2*g)*τ*Real.exp (c*τ)
  let C₁ := ((2*g)+((a₀/r₀+e)*C₀+(2*d))*τ)*Real.exp (c*τ)
  obtain ⟨hr₀,hC₀,hC₁,hRadiusBound,hC₀Bound,hC₁Bound⟩ :=
    hBounds hR (show 0 ≤ 2*g by positivity) (show 0 ≤ 2*d by positivity)
  have hρ : 0 < ρ := div_pos hr₀ (by norm_num)
  refine ⟨ρ⁻¹,C₀,C₁,inv_pos.mpr hρ,hC₀,hC₁,?_,?_,?_,?_⟩
  · exact hRadiusBound.trans (mul_le_mul_of_nonneg_right (by linarith only [hP.le]) (by positivity))
  · exact hC₀Bound.trans_eq (by ring)
  · exact hC₁Bound.trans_eq (by ring)
  ·
    intro T μ hT hμ hSlow I S Z V D hSpace hV hD hTime hInitial K hK G hG hOff hInput W
    obtain ⟨F,Fd,hF,hFd,hFW,hFdW,hFt⟩ := exists_slabSource_coordinateTraces hT hK hG hOff
    have hRadius : a*(3*R) ≤ 1/2 := by
      apply le_of_eq
      dsimp only [a]
      field_simp [hR.ne'] <;> ring
    have hBudget (t : I) (N : ℕ) : seedWordPartial a N (fun l => F l t) ≤ (2*g)*μ^2 ∧
        seedWordPartial a N (fun l => Fd l t) ≤ (2*d)*μ^3 := by
      have hb {c : ℝ} (hc : 0 ≤ c) {f : Space → AcousticFibre} {U : Word → H}
          (hU : ∀ l, (U l : Space → AcousticFibre) =ᵐ[volume] orderedDerivative (l.map axis) f)
          (hB : SpatialGevreyL2 f c R) : seedWordPartial a N U ≤ 2*c := by
        apply seedWordPartial_le_of_factorial_growth ha hR.le hc hRadius
        intro l
        have h := hB l
        rw [Lp.norm_def,eLpNorm_congr_ae (hU l),toReal_eLpNorm h.1.1]
        exact h.2
      exact ⟨(hb (by positivity) (fun l => hF l t) (hInput t).1).trans_eq (by ring),
        (hb (by positivity) (fun l => hFd l t) (hInput t).2).trans_eq (by ring)⟩
    obtain ⟨S₀,U,Ut,hAs,hBs,hStart,hU,hUt,hUTime,hEq,hUbudget⟩ :=
      hSolveUniform ha (show 0 ≤ 2*g by positivity) (show 0 ≤ 2*d by positivity)
        hT hμ hSlow Z V D hSpace hV hD hTime hInitial F Fd hFW hFdW hFt hBudget
    have hF₀ (t : I) : (F [] t : Space → AcousticFibre) =ᵐ[volume] fun x => G (t,x) := hF [] t
    obtain ⟨P,Pt,hP,hPt,hP₀,hPx,hPtx,hPtTime,hPDE,hSmooth,hSupport⟩ := exists_seedMean_smoothReadout
      hT hK Z S₀ U Ut (F []) G hSpace hTime hAs hBs hF₀ hG hOff (hStart []) hU hUt hUTime hEq
    refine ⟨P,Pt,hP₀,hPx,hPtTime,fun t x => by
      simpa only [W,projIcc_of_mem hT.le t.property,Subtype.coe_eta] using hPDE t x,
      hSmooth,hSupport,fun t => ?_⟩
    have hEach (Y : Word → Trace T H) (Yphys : Word → Trace T Cᵇ) (C : ℝ)
        (hYP : ∀ l, (Y l t : Space → AcousticFibre) =ᵐ[volume] Yphys l t)
        (hYS : ∀ l x, HasFDerivAt (Yphys l t : Space → AcousticFibre)
          (soundSpatialDifferential (fun i => Yphys (i::l) t x)) x)
        (hBound : ∀ n, seedWordPartial ρ n (fun l => Y l t) ≤ C) :
        SpatialGevreyL2 (Yphys [] t : Space → AcousticFibre) C ρ⁻¹ := by
      refine spatialGevreyL2_of_seedWordPartial hρ _ (fun l => Y l t) (fun l => ?_) hBound
      exact (hYP l).trans (Eventually.of_forall (congrFun (soundSpatialJets_eq_orderedDerivative _ hYS l)))
    exact ⟨hEach U P _ (fun l => hP l t) (fun l x => hPx l t x) (fun n => (hUbudget t n).1),
      hEach Ut Pt _ (fun l => hPt l t) (fun l x => hPtx l t x) (fun n => (hUbudget t n).2)⟩


set_option maxHeartbeats 12000000 in
theorem exists_seedMean_actualGevrey_of_compactSource (b : ℕ) {τ r M A R g d : ℝ}
    (hτ : 0 ≤ τ) (hr : 0 < r) (hM : 0 < M) (hA : 0 < A)
    (hR : 0 < R) (hg : 0 ≤ g) (hd : 0 ≤ d) :
    ∃ Q C₀ C₁ : ℝ, 0 < Q ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ {T μ : ℝ} (hT : 0 < T), 0 < μ → μ*T ≤ τ →
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        ∀ (Z : Word → Trace T Cᵇ) (V D : Word → Trace T H),
          (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
            (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
          (∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t) →
          (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[volume]
            fun x => soundPhysicalRHS l (fun j => Z j t x)) →
          (∀ l, ∃ E : I → Cᵇ, (∀ t x, E t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
            ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (E t) I t) →
          (∀ (t : I) N, gevreyPartialNorm b N r (fun l => V l t) ≤ M*μ ∧
            gevreyPartialNorm b N r (fun l => D l t) ≤ A*μ^2) →
          ∀ {K : Set Space}, IsCompact K → ∀ G : SpaceTime → AcousticFibre,
          ContDiffOn ℝ ∞ G S → (∀ t ∈ I, ∀ x ∉ K, G (t,x) = 0) →
          (∀ t : I, SpatialGevreyL2 (fun x => G (t,x)) (g*μ^2) R ∧
            SpatialGevreyL2 (fun x => soundSlabTimeJet S G 1 (t,x)) (d*μ^3) R) →
          let W (t : I) (x : Space) := soundRest+Z [] t x
          ∃ P Pt : Word → Trace T Cᵇ,
            P [] (leftEndpoint hT.le) = 0 ∧
            (∀ l t x, HasFDerivAt (P l t : Space → AcousticFibre)
              (soundSpatialDifferential (fun i => P (i::l) t x)) x) ∧
            (∀ l (t : I), HasDerivWithinAt (traceExtension hT.le (P l)) (Pt l t) I t) ∧
            (∀ (t : I) x, Pt [] t x = (∑ i, soundPrincipal (axis i) (W t x) (P [i] t x))+
              linearSoundLowerFromSpatialDerivative (fderiv ℝ (W t) x) (P [] t x)+G (t,x)) ∧
            (∀ l, ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (P l) z.1 z.2) S) ∧
            (∃ B : ℝ, 0 < B ∧ ∀ t : I, tsupport (P [] t : Space → AcousticFibre) ⊆ Metric.closedBall 0 B) ∧
            ∀ t : I, SpatialGevreyL2 (P [] t : Space → AcousticFibre) (C₀*μ) Q ∧
              SpatialGevreyL2 (Pt [] t : Space → AcousticFibre) (C₁*μ^2) Q := by
  obtain ⟨P,_,hP⟩ := exists_seedMean_actualGevrey_of_compactSource_polynomial b hτ hr hM hA
  obtain ⟨Q,C₀,C₁,hQ,hC₀,hC₁,_,_,_,hSolve⟩ := hP hR hg hd
  exact ⟨Q,C₀,C₁,hQ,hC₀,hC₁,hSolve⟩

end ChaplyginBlowup.Seed
