import ChaplyginBlowup.SeedMeanGevreyEvolution
import ChaplyginBlowup.SoundMeanPreparedGevreySlab
import ChaplyginBlowup.SoundMeanGevreyCoefficientBudget
import ChaplyginBlowup.SoundMeanOperatorPaths

/-! The prepared seed's zero-data mean on the actual base.
The fixed slow-time bound and Gevrey budgets of that base provide the
coefficients in the differentiated mean equation. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

open Seed TimeSobolev

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 14000000 in
theorem exists_seedMean_on_preparedBase_uniform (b : ℕ) {τ r M A : ℝ}
    (hτ : 0 ≤ τ) (hr : 0 < r) (hM : 0 < M) (hA : 0 < A) :
    ∃ R k c a e : ℝ, 0 < R ∧ 0 ≤ k ∧ 0 ≤ c ∧ 0 ≤ a ∧ 0 ≤ e ∧
      ∀ {rF g f : ℝ}, 0 < rF → 0 ≤ g → 0 ≤ f →
      let r₀ := min rF (1/(24*R))*Real.exp (-k*τ)
      let ρ := r₀/4
      let C₀ := g*τ*Real.exp (c*τ)
      let C₁ := (g+((a/r₀+e)*C₀+f)*τ)*Real.exp (c*τ)
      ∀ {T μ : ℝ} (hT : 0 < T), 0 < μ → μ*T ≤ τ →
        let I := Icc (0:ℝ) T
        ∀ (Z : Word → Trace T Cᵇ) (V D : Word → Trace T H),
          (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
            (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
          (∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t) →
          (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[volume]
            fun x => soundPhysicalRHS l (fun j => Z j t x)) →
          (∀ l, ∃ d : I → Cᵇ,
            (∀ t x, d t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
            ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (d t) I t) →
          (∀ (t : I) N, gevreyPartialNorm b N r (fun l => V l t) ≤ M*μ ∧
            gevreyPartialNorm b N r (fun l => D l t) ≤ A*μ^2) →
          ∀ (F Fd : Word → Trace T H),
            (∀ t l i, IsSpatialWeakDerivative (axis i) (F l t) (F (i::l) t)) →
            (∀ t l i, IsSpatialWeakDerivative (axis i) (Fd l t) (Fd (i::l) t)) →
            (∀ t : I, HasDerivWithinAt (traceExtension hT.le (F [])) (Fd [] t) I t) →
            (∀ (t : I) N, seedWordPartial rF N (fun l => F l t) ≤ g*μ^2 ∧
              seedWordPartial rF N (fun l => Fd l t) ≤ f*μ^3) →
            let W (t : ℝ) (x : Space) := soundRest+Z [] (projIcc 0 T hT.le t) x
            ∃ (S : SymmetricSlabCoefficients T AcousticFibre) (U Ut : Word → Trace T H),
              (∀ t i x, S.principal t i x = soundPrincipal (axis i) (W t x)) ∧
              (∀ t (u : H), (S.lower t u : Space → AcousticFibre) =ᵐ[volume]
                fun x => linearSoundLowerFromSpatialDerivative (fderiv ℝ (W t) x) (u x)) ∧
              (∀ l, U l (leftEndpoint hT.le) = 0) ∧
              (∀ t l i, IsSpatialWeakDerivative (axis i) (U l t) (U (i::l) t)) ∧
              (∀ t l i, IsSpatialWeakDerivative (axis i) (Ut l t) (Ut (i::l) t)) ∧
              (∀ l (t : I), HasDerivWithinAt (traceExtension hT.le (U l)) (Ut l t) I t) ∧
              (∀ t : I, Ut [] t = (∑ i, S.principalOperator t i (U [i] t))+S.lower t (U [] t)+F [] t) ∧
              ∀ (t : I) N, seedWordPartial ρ N (fun l => U l t) ≤ C₀*μ ∧
                seedWordPartial ρ N (fun l => Ut l t) ≤ C₁*μ^2 := by
  obtain ⟨L,E,C,R,hL,hE,hC,hR,hCoeff⟩ := exists_meanSoundSlab_of_preparedGevrey b hr hM hA
  let A₀ (i : Fin 3) := ‖soundPrincipal (axis i)‖
  let B₀ := ∑ i : Fin 3, ‖(soundPrincipal (axis i)).flip‖
  let k := ∑ i : Fin 3, 6*(A₀ i*L*(4*R))
  let d := 2*(B₀*(L*(4*R)))
  let a := 2*((∑ i, A₀ i)*E)
  let e := 2*(B₀*(E*(4*R)))
  have hB₀ : 0 ≤ B₀ := sum_nonneg fun i _ => norm_nonneg (soundPrincipal (axis i)).flip
  have hk : 0 ≤ k := sum_nonneg fun _ _ => by dsimp only [A₀]; positivity
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have ha : 0 ≤ a := mul_nonneg (by norm_num)
    (mul_nonneg (sum_nonneg fun i _ => norm_nonneg (soundPrincipal (axis i))) hE.le)
  have he : 0 ≤ e := by dsimp only [e]; positivity
  refine ⟨R,k,C+d,a,e,hR,hk,add_nonneg hC.le hd,ha,he,?_⟩
  intro rF g f hrF hg hf r₀ ρ C₀ C₁
  let r₁ := min rF (1/(24*R))
  have hr₁ : 0 < r₁ := lt_min hrF (div_pos zero_lt_one (mul_pos (by norm_num) hR))
  intro T μ hT hμ hTμ I Z V D hSpace hV hD hTime hGevrey F Fd hFW hFdW hFdt hF W
  obtain ⟨Q,S,hQ,hQt,hZGe,hAs,hBs,hGrowth⟩ := hCoeff hT hμ Z V D hSpace hV hD hTime hGevrey
  obtain ⟨P,B,Pd,Bd,hP₀,hB₁,hPc,hBc,hPw,hBw,hPt,hBt,hPdw,hBdw,hPRep,hBRep,hPdRep,hBdRep⟩ :=
    exists_meanSoundOperatorPaths hT S Z Q hSpace hQt hAs hBs
  have hZ (t : I) : ContDiff ℝ ∞ (Z [] t : Space → AcousticFibre) :=
    soundSpatialJets_contDiff _ (fun l x => hSpace l t x) []
  have hQd (t : I) : ContDiff ℝ ∞ (Q [] t : Space → AcousticFibre) :=
    soundSpatialJets_contDiff _ (fun l x => hasFDerivAt_soundTimeJet_spatial hT Z
      (fun j s => Q j s) hSpace hQt l t x) []
  have hPA (t : I) (i : Fin 3) (l : List Space) (u : H) :
      (P t i l u : Space → AcousticFibre) =ᵐ[volume]
        fun x => orderedDerivative l (soundPrincipal (axis i) ∘ (fun y => soundRest+Z [] t y)) x (u x) := by
    simpa only [projIcc_of_mem hT.le t.property, Subtype.coe_eta] using hPRep t i l u
  have hBA (t : I) (l : List Space) (u : H) :
      (B t l u : Space → AcousticFibre) =ᵐ[volume]
        fun x => orderedDerivative l (linearSoundLowerFromSpatialDerivative ∘ fderiv ℝ
          (Z [] t : Space → AcousticFibre)) x (u x) := by
    have hEq : fderiv ℝ (W t) = fderiv ℝ (Z [] t : Space → AcousticFibre) := by
      funext x
      have hW : W t = fun x => soundRest+Z [] t x := by
        simp only [W,projIcc_of_mem hT.le t.property,Subtype.coe_eta]
      rw [hW]
      exact (((hSpace [] t x).const_add soundRest).fderiv).trans (hSpace [] t x).fderiv.symm
    have h := hBRep t l u
    change (B t l u : Space → AcousticFibre) =ᵐ[volume]
      fun x => orderedDerivative l (linearSoundLowerFromSpatialDerivative ∘ fderiv ℝ (W t)) x (u x) at h
    simpa only [hEq] using h
  obtain ⟨U,Ut,hStart,hU,hUt,hDER,hEq,hBud⟩ := S.exists_seedMean_gevreyEvolution hT.le hμ hTμ
    hr₁ hk hd (add_nonneg hC.le hd) ha he hf hg
    ((add_le_add hGrowth (le_refl (d*μ))).trans_eq (by ring))
    P B (fun i l => hPc i (l.map axis)) (fun l => hBc (l.map axis)) hP₀ hB₁
    (fun t _ i l e => hPw t i l e) (fun t _ l e => hBw t l e)
    (fun i l => Pd i (l.map axis)) (fun l => Bd (l.map axis)) F Fd hFW hFdW
    (fun t i j d u w hu => by simpa only [List.map_cons,add_comm] using hPdw i (j.map axis) t (axis d) hu)
    (fun t j d u w hu => by simpa only [List.map_cons,add_comm] using hBdw (j.map axis) t (axis d) hu)
    hFdt (fun i t => hPt i [] t) (fun t => hBt [] t)
    (fun hs hsr N t => by
      rename_i s
      have hSmall : s*(3*(4*R)) ≤ 1/2 := calc
        _ ≤ (1/(24*R))*(3*(4*R)) := mul_le_mul_of_nonneg_right (hsr.trans (min_le_right _ _)) (by positivity)
        _ = _ := by field_simp [hR.ne'] <;> ring
      have hSmall' : s*(3*R) ≤ 1/2 :=
        (mul_le_mul_of_nonneg_left (by linarith [hR.le]) hs.le).trans hSmall
      have hsg : s ≤ rF := hsr.trans (min_le_left _ _)
      refine ⟨?_,?_,?_,?_,
        (seedWordPartial_mono_radius hs.le hsg N _).trans (hF t N).1,
        (seedWordPartial_mono_radius hs.le hsg N _).trans (hF t N).2⟩
      · refine (sum_le_sum fun i _ => soundMean_principalGevreyBudget_le hs hR.le
          (mul_nonneg hL.le hμ.le) hSmall N _ (hZ t) (hZGe t).1 soundRest i (P t i) (hPA t i)).trans_eq ?_
        change _ = (∑ i : Fin 3, 6*(A₀ i*L*(4*R)))*μ
        rw [Finset.sum_mul]
        exact sum_congr rfl (fun i _ => by dsimp only [A₀]; ring)
      · exact (soundMean_lowerGevreyBudget_le hs hR.le (mul_nonneg hL.le hμ.le) hSmall N _
          (hZ t) (fun l _ => (hZGe t).1 l) (B t) (hBA t)).trans_eq (by dsimp only [B₀,d]; ring)
      · intro i
        have hAi : A₀ i ≤ ∑ j, A₀ j := single_le_sum (fun j _ => norm_nonneg (soundPrincipal (axis j)))
          (mem_univ i)
        apply (soundMean_timePrincipalGevreyBudget_le hs hR.le (mul_nonneg hE.le (sq_nonneg μ))
          hSmall' N _ (hQd t) (hZGe t).2 i (fun l => Pd i l t) (fun l u => hPdRep i l t u)).trans
        have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAi (mul_nonneg hE.le (sq_nonneg μ)))
          (by norm_num : (0:ℝ) ≤ 2)
        exact hh.trans_eq (by dsimp only [a,A₀]; ring)
      · exact (soundMean_lowerGevreyBudget_le hs hR.le (mul_nonneg hE.le (sq_nonneg μ))
          hSmall N _ (hQd t) (fun l _ => (hZGe t).2 l) (fun l => Bd l t) (fun l u => hBdRep l t u)).trans_eq
          (by dsimp only [B₀,e]; ring))
  exact ⟨S,U,Ut,hAs,hBs,hStart,hU,hUt,hDER,hEq,fun t N => hBud N t⟩


set_option maxHeartbeats 9000000 in
theorem exists_seedMean_on_preparedBase (b : ℕ) {τ r M A rF g f : ℝ}
    (hτ : 0 ≤ τ) (hr : 0 < r) (hM : 0 < M) (hA : 0 < A)
    (hrF : 0 < rF) (hg : 0 ≤ g) (hf : 0 ≤ f) :
    ∃ ρ C₀ C₁ : ℝ, 0 < ρ ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ {T μ : ℝ} (hT : 0 < T), 0 < μ → μ*T ≤ τ →
        let I := Icc (0:ℝ) T
        ∀ (Z : Word → Trace T Cᵇ) (V D : Word → Trace T H),
          (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
            (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
          (∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t) →
          (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[volume]
            fun x => soundPhysicalRHS l (fun j => Z j t x)) →
          (∀ l, ∃ d : I → Cᵇ,
            (∀ t x, d t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
            ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (d t) I t) →
          (∀ (t : I) N, gevreyPartialNorm b N r (fun l => V l t) ≤ M*μ ∧
            gevreyPartialNorm b N r (fun l => D l t) ≤ A*μ^2) →
          ∀ (F Fd : Word → Trace T H),
            (∀ t l i, IsSpatialWeakDerivative (axis i) (F l t) (F (i::l) t)) →
            (∀ t l i, IsSpatialWeakDerivative (axis i) (Fd l t) (Fd (i::l) t)) →
            (∀ t : I, HasDerivWithinAt (traceExtension hT.le (F [])) (Fd [] t) I t) →
            (∀ (t : I) N, seedWordPartial rF N (fun l => F l t) ≤ g*μ^2 ∧
              seedWordPartial rF N (fun l => Fd l t) ≤ f*μ^3) →
            let W (t : ℝ) (x : Space) := soundRest+Z [] (projIcc 0 T hT.le t) x
            ∃ (S : SymmetricSlabCoefficients T AcousticFibre) (U Ut : Word → Trace T H),
              (∀ t i x, S.principal t i x = soundPrincipal (axis i) (W t x)) ∧
              (∀ t (u : H), (S.lower t u : Space → AcousticFibre) =ᵐ[volume]
                fun x => linearSoundLowerFromSpatialDerivative (fderiv ℝ (W t) x) (u x)) ∧
              (∀ l, U l (leftEndpoint hT.le) = 0) ∧
              (∀ t l i, IsSpatialWeakDerivative (axis i) (U l t) (U (i::l) t)) ∧
              (∀ t l i, IsSpatialWeakDerivative (axis i) (Ut l t) (Ut (i::l) t)) ∧
              (∀ l (t : I), HasDerivWithinAt (traceExtension hT.le (U l)) (Ut l t) I t) ∧
              (∀ t : I, Ut [] t = (∑ i, S.principalOperator t i (U [i] t))+S.lower t (U [] t)+F [] t) ∧
              ∀ (t : I) N, seedWordPartial ρ N (fun l => U l t) ≤ C₀*μ ∧
                seedWordPartial ρ N (fun l => Ut l t) ≤ C₁*μ^2 := by
  obtain ⟨R,k,c,a,e,hR,hk,hc,ha,he,hSolve⟩ :=
    exists_seedMean_on_preparedBase_uniform b hτ hr hM hA
  let r₀ := min rF (1/(24*R))*Real.exp (-k*τ)
  have hr₀ : 0 < r₀ := mul_pos
    (lt_min hrF (div_pos zero_lt_one (mul_pos (by norm_num) hR))) (Real.exp_pos _)
  let C₀ := g*τ*Real.exp (c*τ)
  let C₁ := (g+((a/r₀+e)*C₀+f)*τ)*Real.exp (c*τ)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  exact ⟨r₀/4,C₀,C₁,div_pos hr₀ (by norm_num),hC₀,hC₁,hSolve hrF hg hf⟩

end ChaplyginBlowup.Acoustic
