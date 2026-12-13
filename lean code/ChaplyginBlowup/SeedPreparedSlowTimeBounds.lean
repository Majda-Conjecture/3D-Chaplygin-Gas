import ChaplyginBlowup.SeedBasePhysicalCauchy
import ChaplyginBlowup.SeedBaseCauchyGrowth
import ChaplyginBlowup.SoundCauchyFriedrichsBridge
import ChaplyginBlowup.SoundCauchyGevreyBounds
import ChaplyginBlowup.SoundCauchyTimeJetLimit
import ChaplyginBlowup.SoundCauchyTimeWeakDerivative

/-! The state and its prepared quadratic time derivative are estimated
on one actual compact Chaplygin flow on the slow-time interval. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

set_option maxHeartbeats 17000000 in
theorem exists_seedBasePreparedSlowTimeBounds (b : ℕ) (hb : 3 ≤ b) :
    ∃ τ₀ μ₀ r M A B : ℝ, 0 < τ₀ ∧ 0 < μ₀ ∧ 0 < r ∧ 0 < M ∧ 0 < A ∧ 0 < B ∧
      ∀ X : ℝ, 2 ≤ X → ∀ (τ μ : ℝ) (hτ : 0 < τ), τ ≤ τ₀ → ∀ hμ : 0 < μ, μ ≤ μ₀ →
        let T := τ/μ
        let I := Icc (0:ℝ) T
        ∃ (w : Flow) (Z : List (Fin 3) → C(I,Cᵇ)) (V D : List (Fin 3) → C(I,H)),
          SolvesOn w T ∧ w.v 0 = (μ • seedBaseField X) ∧ w.ρ 0 = (fun _ => 1) ∧
          (∀ t ∈ Ico 0 T, Function.Odd (w.v t) ∧ Function.Even (w.ρ t)) ∧
          (∀ t ∈ Ico 0 T, ∀ x : Space, 2+t < ‖x‖ → w.v t x = 0 ∧ w.ρ t x = 1) ∧
          (∀ s : ℝ, w.SobolevRegularity s T) ∧
          (∀ t : I, ∀ x, w.v t x = (Z [] t x).snd ∧ (w.ρ t x)⁻¹ = 1+(Z [] t x).fst) ∧
          (∀ t : I, ∀ x, ‖w.v t x‖ ≤ B*μ ∧ 1/2 ≤ w.ρ t x ∧ w.ρ t x ≤ 3/2) ∧
          (∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t) ∧
          (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[volume]
            fun x => soundPhysicalRHS l (fun j => Z j t x)) ∧
          (∀ l t i, IsSpatialWeakDerivative (axis i) (V l t) (V (i::l) t)) ∧
          (∀ l t i, IsSpatialWeakDerivative (axis i) (D l t) (D (i::l) t)) ∧
          (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
            (soundSpatialDifferential (fun i => Z (i::l) t x)) x) ∧
          (∀ l t, HasDerivWithinAt (TimeSobolev.traceExtension (div_nonneg hτ.le hμ.le : 0 ≤ T)
            (V l)) (D l t) I t) ∧
          (∀ l, ∃ F : I → Cᵇ,
            (∀ t x, F t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
            ∀ t : I, HasDerivWithinAt (TimeSobolev.traceExtension (div_nonneg hτ.le hμ.le : 0 ≤ T)
              (Z l)) (F t) I t) ∧
          ∀ (t : I) N, gevreyPartialNorm b N r (fun l => V l t) ≤ M*μ ∧
            gevreyPartialNorm b N r (fun l => D l t) ≤ A*μ^2 := by
  obtain ⟨τbase,μ₀,B,baseBudget,hτbase,hμ₀,hB,_,hBase⟩ := exists_seedBasePhysicalCauchy
  obtain ⟨r,M,hr,hM,hData⟩ := exists_seedBaseCauchyJet_finiteGevrey b
  obtain ⟨G,E,A,hG,hE,hA,hUniform⟩ := exists_soundFriedrichs_approximation_preparedGevrey b hb
  let L₁ := 9*G*M/r
  let L₂ := 32*E*M/r
  have hL₁ : 0 < L₁ := by dsimp only [L₁]; positivity
  have hL₂ : 0 < L₂ := by dsimp only [L₂]; positivity
  have hLog : 0 < Real.log 2 := Real.log_pos one_lt_two
  let τ₀ := min τbase (min (Real.log 2/L₁) (Real.log 2/L₂))
  let C := A*(8*M/r)*M*Real.exp (L₂*τ₀)
  have hτ₀ : 0 < τ₀ := lt_min hτbase (lt_min (div_pos hLog hL₁) (div_pos hLog hL₂))
  refine ⟨τ₀,μ₀,r/8,4*M,C,B,hτ₀,hμ₀,by positivity,by positivity,by dsimp only [C]; positivity,hB,?_⟩
  intro X hX τ μ hτ hτB hμ hμB T I
  have hT : 0 < T := div_pos hτ hμ
  have hτBase : τ ≤ τbase := hτB.trans (min_le_left _ _)
  have hTime₁ : L₁*τ ≤ Real.log 2 := by
    have hh := (le_div_iff₀ hL₁).mp (hτB.trans ((min_le_right ..).trans (min_le_left ..)))
    simpa only [mul_comm] using hh
  have hTime₂ : L₂*τ ≤ Real.log 2 := by
    have hh := (le_div_iff₀ hL₂).mp (hτB.trans ((min_le_right ..).trans (min_le_right ..)))
    simpa only [mul_comm] using hh
  have hTime₁' : (9*G*(μ*M)/r)*T ≤ Real.log 2 := by
    convert hTime₁ using 1
    dsimp only [L₁,T]
    field_simp [hr.ne',hμ.ne'] <;> ring
  have hTime₂' : (2*E*(4*μ*M)/(r/4))*T ≤ Real.log 2 := by
    convert hTime₂ using 1
    dsimp only [L₂,T]
    field_simp [hr.ne',hμ.ne'] <;> ring
  obtain ⟨w,V,Z,hw,hv₀,hρ₀,hSym,hOut,hSob,hState,hBound,hV,hVWeak,hSpace,hD,hTime,_,hApprox⟩ :=
    hBase X hX τ μ hτ hτBase hμ hμB
  obtain ⟨Y,hStart,hWeak,hY,hVLim,hZLim,hVL2⟩ := hApprox
  choose U hUY hUD using fun n => exists_soundFriedrichs_path_from_closed_Cauchy hT n (Y n) (hY n)
  have hUSame (n : ℕ) (l : List Space) (s : ℝ) (hs : s ∈ Icc 0 T) : U n s l = Y n l s :=
    hUY n l hs
  choose D hDRep hDT using hD
  have hRest : (∑ i : Fin 3, soundRestAxisL2 i (seedBaseCauchyJet 1 X [axis i])) = 0 := by
    apply soundRestAxisL2_sum_eq_zero_of_divergenceFree (seedBaseField X) (seedBaseField_divergence X)
    intro i
    refine (seedBaseCauchyJet_ae 1 X [axis i]).trans (Eventually.of_forall fun x => ?_)
    rw [seedBaseCauchyPerturbation_ordered,one_smul]
    rfl
  have hApproximations (n : ℕ) (t : I) (N : ℕ) :=
    hUniform hT.le hr hM hμ hTime₁' hTime₂' (seedBaseCauchyJet 1 X)
      (seedBaseCauchyJet_weakDerivative 1 X) hRest (hData X hX) n (U n)
      (fun l => by
        rw [hUSame n l 0 ⟨le_rfl,hT.le⟩,hStart n l,seedBaseCauchyJet_smul])
      (fun s hs l e => by rw [hUSame n l s hs,hUSame n (e::l) s hs]; exact hWeak n l e s)
      (hUD n) t N
  have hVLim' (l : List (Fin 3)) (t : I) :
      Tendsto (fun n => U n t (l.map axis)) atTop (𝓝 (V l t)) :=
    (hVLim l t).congr' (Eventually.of_forall fun n => (hUSame n (l.map axis) t t.property).symm)
  have hDLim (l : List (Fin 3)) (t : I) :
      Tendsto (fun n => soundFriedrichsTimeJet n (U n t []) (l.map axis)) atTop (𝓝 (D l t)) := by
    refine (soundMollifiedCauchy_timeJet_tendsto Y Z V
      (fun n t l e => hWeak n l e t) hV hZLim hVL2 D hDRep l t).congr' ?_
    apply Eventually.of_forall
    intro n
    change spatialMollifierJet n (l.map axis) (soundMollifiedFlux n (Y n [] t)) =
      spatialMollifierJet n (l.map axis) (∑ i : Fin 3, soundFriedrichsDirection n i (U n t []))
    rw [hUSame n [] t t.property,soundMollifiedFlux_eq_sum_friedrichs]
  have hDWeak (l : List (Fin 3)) (t : I) (i : Fin 3) :
      IsSpatialWeakDerivative (axis i) (D l t) (D (i::l) t) :=
    TimeSobolev.spatialWeakDerivative_of_timeTraces hT (axis i) (V l) (V (i::l)) (D l) (D (i::l))
      (fun s => hVWeak l s i) (hDT l) (hDT (i::l)) t
  refine ⟨w,Z,V,D,hw,hv₀,hρ₀,hSym,hOut,hSob,hState,hBound,hV,hDRep,hVWeak,hDWeak,hSpace,hDT,hTime,?_⟩
  intro t N
  have hN₁ : gevreyPartialNorm b N (r/2) (fun l => V l t) ≤ 4*μ*M :=
    le_of_tendsto (gevreyPartialNorm_tendsto b N (r/2)
      (fun n l => U n t (l.map axis)) (fun l => V l t) (fun l => hVLim' l t))
      (Eventually.of_forall fun n => (hApproximations n t N).1)
  have hN₂ : gevreyPartialNorm b N (r/8) (fun l => D l t) ≤
      A*μ^2*(8*M/r)*M*Real.exp (E*(32*μ*M/r)*(t:ℝ)) :=
    le_of_tendsto (gevreyPartialNorm_tendsto b N (r/8)
      (fun n l => soundFriedrichsTimeJet n (U n t []) (l.map axis)) (fun l => D l t) (fun l => hDLim l t))
      (Eventually.of_forall fun n => (hApproximations n t N).2)
  refine ⟨((gevreyPartialNorm_mono_radius b N (by positivity) (by linarith) _).trans hN₁).trans_eq (by ring),
    hN₂.trans ?_⟩
  have hExp : E*(32*μ*M/r)*(t:ℝ) ≤ L₂*τ₀ := calc
    _ ≤ E*(32*μ*M/r)*T := mul_le_mul_of_nonneg_left t.property.2 (by positivity)
    _ = L₂*τ := by dsimp only [T,L₂]; field_simp [hr.ne',hμ.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hτB hL₂.le
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)).trans_eq
    (by dsimp only [C]; ring)

end ChaplyginBlowup.Seed
