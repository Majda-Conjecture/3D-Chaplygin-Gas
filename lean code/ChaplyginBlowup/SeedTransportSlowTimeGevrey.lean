import ChaplyginBlowup.SymmetricSlabFromCoefficientTraces
import ChaplyginBlowup.SeedClassicalTransportReadout
import ChaplyginBlowup.SeedLinearGevreyBudget
import ChaplyginBlowup.SeedGevreyWordBudget
import ChaplyginBlowup.SlabStrongGevreyBound

/-! On the slow-time slab, coefficient jets of size μ give an energy
bound at a radius whose lower bound depends only on the slow time. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

local notation "E" => AcousticFibre
local notation "H" => HilbertSpatialL2 E
local notation "Mᵇ" => (Space →ᵇ (E →L[ℝ] E))
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 19000000 in
theorem exists_seedTransport_fixedSlowTimeGevrey {C R τ₀ : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hτ₀ : 0 ≤ τ₀) :
    ∃ A Q₀ : ℝ, 0 < A ∧ 0 < Q₀ ∧
      ∀ {Rd : ℝ}, R ≤ Rd →
      ∀ {T μ M₀ G₀ : ℝ} (hT : 0 < T), 0 ≤ μ → μ*T ≤ τ₀ → 0 ≤ M₀ → 0 ≤ G₀ →
        let I := Icc (0:ℝ) T
        let Ω := I ×ˢ (univ : Set Space)
        ∀ (P : Fin 3 → List Space → Trace T Mᵇ) (Q : List Space → Trace T Mᵇ),
          (∀ i t, ContDiff ℝ ∞ (P i [] t : Space → E →L[ℝ] E)) →
          (∀ t, ContDiff ℝ ∞ (Q [] t : Space → E →L[ℝ] E)) →
          (∀ i l t x, P i l t x = orderedDerivative l (P i [] t) x) →
          (∀ l t x, Q l t x = orderedDerivative l (Q [] t) x) →
          (∀ i t x u v, inner ℝ u (P i [] t x v) = inner ℝ (P i [] t x u) v) →
          (∀ i (l : Word) t, ‖P i (l.map axis) t‖ ≤ (C*μ)*R^l.length*(l.length.factorial:ℝ)^2) →
          (∀ (l : Word) t, ‖Q (l.map axis) t‖ ≤ (C*μ)*R^l.length*(l.length.factorial:ℝ)^2) →
          ∀ {K : Set Space}, IsCompact K →
          ∀ (W G : SpaceTime → E) (v : SpaceTime → Space),
          ContDiffOn ℝ ∞ W Ω → ContDiffOn ℝ ∞ G Ω →
          (∀ t ∈ I, ∀ x ∉ K, W (t,x) = 0) → (∀ t ∈ I, ∀ x ∉ K, G (t,x) = 0) →
          (∀ (t : I) i x u, P i [] t x u = -(v (t,x) i) • u) →
          (∀ (t : I) x, fderivWithin ℝ W Ω (t,x) (1,v (t,x)) = Q [] t x (W (t,x))+G (t,x)) →
          SpatialGevreyL2 (fun x => W (0,x)) M₀ Rd →
          (∀ t : I, SpatialGevreyL2 (fun x => G (t,x)) G₀ Rd) →
          ∀ t : I, SpatialGevreyL2 (fun x => W (t,x)) (A*(M₀+G₀*(t:ℝ))) (Q₀*(1+12*Rd)) := by
  let k := (6*R)*(3*C)
  let growth := (∑ i : Fin 3, (3*(C*R))*‖axis i‖/2)+3*C
  let A := 2*Real.exp (growth*τ₀)
  refine ⟨A,Real.exp (k*τ₀),by dsimp only [A]; positivity,Real.exp_pos _,?_⟩
  intro Rd hRd
  have hRdp : 0 < Rd := hR.trans_le hRd
  let r := (1+12*Rd)⁻¹
  let r₁ := r*Real.exp (-(k*τ₀))
  have hr : 0 < r := by dsimp [r]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hGrowth : 0 ≤ growth := by dsimp only [growth]; positivity
  have hr₁ : 0 < r₁ := mul_pos hr (Real.exp_pos _)
  have hrRd : r*(3*Rd) ≤ 1/2 := by
    have hp : 0 < 1+12*Rd := by positivity
    dsimp only [r]
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hp).mpr (by linarith)
  have hrR : r*(3*R) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRd (by norm_num)) hr.le).trans hrRd
  intro T μ M₀ G₀ hT hμ hSlow hM₀ hG₀ I Ω
  intro P Q hPs hQs hP hQ hSym hAP hBQ K hK W G v hW hG hWK hGK hPv hM hInitial hForcing
  have hCμ : 0 ≤ C*μ := mul_nonneg hC.le hμ
  let d (_ : Fin 3) := 3*(C*R)*μ
  have hd (i : Fin 3) : 0 ≤ d i := by dsimp only [d]; positivity
  have hBoundP (i : Fin 3) (t : I) : ‖P i [] t‖ ≤ C*μ := by
    simpa only [List.map_nil,List.length_nil,pow_zero,Nat.factorial_zero,Nat.cast_one,one_pow,mul_one] using hAP i [] t
  have hBoundQ (t : I) : ‖Q [] t‖ ≤ C*μ := by
    simpa only [List.map_nil,List.length_nil,pow_zero,Nat.factorial_zero,Nat.cast_one,one_pow,mul_one] using hBQ [] t
  have hDP (i : Fin 3) (t : I) (x : Space) :
      ‖fderiv ℝ (P i [] t : Space → E →L[ℝ] E) x‖ ≤ d i := by
    apply (opNorm_le_sum_axis _).trans
    calc
      _ ≤ ∑ _j : Fin 3, (C*μ)*R := by
        apply sum_le_sum
        intro j _
        have he : fderiv ℝ (P i [] t : Space → E →L[ℝ] E) x (axis j) = P i [axis j] t x :=
          (hP i [axis j] t x).symm
        rw [he]
        exact ((P i [axis j] t).norm_coe_le_norm x).trans (by
          simpa only [List.map_cons,List.map_nil,List.length_cons,List.length_nil,
            Nat.zero_add,pow_one,Nat.factorial_one,Nat.cast_one,one_pow,mul_one] using hAP i [j] t)
      _ = d i := by
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,d]
        ring
  obtain ⟨S,B,L,hSg,hSrep,hB₀,hL₀,hB,hL,hBw,hLw,_,hLrep⟩ :=
    exists_symmetricSlab_of_coefficientTraces hT.le P Q hPs hQs hP hQ hSym
      (fun _ => C*μ) d (C*μ) hd hCμ hBoundP hDP hBoundQ
  have hReadP (t : I) (i : Fin 3) (x : Space) (u : E) :
      S.principal t i x u = -(v (t,x) i) • u := by
    rw [hSrep,projIcc_of_mem hT.le t.property,Subtype.coe_eta]
    exact hPv t i x u
  have hReadQ (t : I) (u : H) : (S.lower t u : Space → E) =ᵐ[volume]
      fun x => Q [] t x (u x) := by
    have he := hLrep (t:ℝ) [] u
    rw [hL₀,projIcc_of_mem hT.le t.property,Subtype.coe_eta] at he
    exact he
  obtain ⟨U,F,hU,hF,hUw,hFw,hUt⟩ :=
    exists_seedTransport_strongTraces hT S hK W G v (fun t x => Q [] (projIcc 0 T hT.le t) x)
      hReadP (fun t u => by simpa only [projIcc_of_mem hT.le t.property,Subtype.coe_eta] using hReadQ t u)
      hW hG hWK hGK (by
        rintro ⟨t,x⟩ hz
        let s : I := ⟨t,hz.1⟩
        simpa only [projIcc_of_mem hT.le hz.1] using hM s x)
  have hNorm {z : Space → E} {V : Word → H} {M : ℝ}
      (hV : ∀ l, (V l : Space → E) =ᵐ[volume] orderedDerivative (l.map axis) z)
      (hG : SpatialGevreyL2 z M Rd) (l : Word) :
      ‖V l‖ ≤ M*Rd^l.length*(l.length.factorial:ℝ)^2 := by
    rw [Lp.norm_def,eLpNorm_congr_ae (hV l),toReal_eLpNorm (hG l).1.1]
    exact (hG l).2
  have hInitial' (N : ℕ) : seedWordPartial r N (fun l => U l (leftEndpoint hT.le)) ≤ 2*M₀ :=
    seedWordPartial_le_of_factorial_growth hr hRdp.le hM₀ hrRd N _
      (hNorm (fun l => hU l (leftEndpoint hT.le)) hInitial)
  let ρ (t : ℝ) := r*Real.exp (-(k*μ)*t)
  have hρ (t : I) : 0 < ρ t := mul_pos hr (Real.exp_pos _)
  have hρr (t : I) : ρ t ≤ r := by
    have h : Real.exp (-(k*μ)*(t:ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg hk hμ)) t.property.1)
    exact (mul_le_mul_of_nonneg_left h hr.le).trans_eq (mul_one _)
  have hρR (t : I) : ρ t*(3*R) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (hρr t) (by positivity)).trans hrR
  have hρRd (t : I) : ρ t*(3*Rd) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (hρr t) (by positivity)).trans hrRd
  have hBudget (N : ℕ) (t : I) :
      (∑ i : Fin 3, (ρ t)⁻¹*∑ m ∈ range (N+1), seedGevreyWeight (ρ t) m *
        (if m = 0 then 0 else coordinateWordSum (fun l : Word => ‖B t i (l.map axis)‖) m)) ≤ k*μ ∧
      seedWordPartial (ρ t) N (fun l => L t (l.map axis)) ≤ 2*(C*μ) ∧
      seedWordPartial (ρ t) N (fun l => F l t) ≤ 2*G₀ := by
    have ht : projIcc 0 T hT.le t = t := projIcc_of_mem hT.le t.property
    obtain ⟨h₁,h₂⟩ := seedLinearGevreyBudget_of_jetBounds hR (hρ t) (hρR t) N
      (fun _ => C*μ) (C*μ) (fun _ => hCμ) hCμ
      (fun i l => ‖B t i (l.map axis)‖) (fun l => ‖L t (l.map axis)‖)
      (fun i l _ => (hB t i (l.map axis)).trans (by rw [ht]; exact hAP i l t))
      (fun l => (hL t (l.map axis)).trans (by rw [ht]; exact hBQ l t))
    refine ⟨h₁.trans_eq ?_,h₂,seedWordPartial_le_of_factorial_growth (hρ t) hRdp.le hG₀ (hρRd t) N _
      (hNorm (fun l => hF l t) (hForcing t))⟩
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,k]
    ring
  have hBound := S.strongTrace_gevrey_le hT.le hr (mul_nonneg hk hμ) (by positivity : 0 ≤ 2*(C*μ))
    (by positivity : 0 ≤ 2*G₀) (by positivity : 0 ≤ 2*M₀) B L hB₀ hL₀
    (fun t _ i l e _ _ hw => hBw t i l e hw) (fun t _ l e _ _ hw => hLw t l e hw)
    U F hUw hFw hUt hInitial' hBudget
  intro t
  have hμt : μ*(t:ℝ) ≤ τ₀ := (mul_le_mul_of_nonneg_left t.property.2 hμ).trans hSlow
  have hRadius : r₁ ≤ ρ t := by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hr.le
    calc
      _ ≤ -(k*(μ*(t:ℝ))) := neg_le_neg (mul_le_mul_of_nonneg_left hμt hk)
      _ = _ := by ring
  have hInv : r₁⁻¹ = Real.exp (k*τ₀)*(1+12*Rd) := by
    rw [show r₁ = (1+12*Rd)⁻¹*Real.exp (-(k*τ₀)) from rfl,mul_inv_rev,Real.exp_neg,inv_inv,inv_inv]
  rw [← hInv]
  apply spatialGevreyL2_of_seedWordPartial hr₁ _ (fun l => U l t) (fun l => hU l t)
  intro N
  refine (seedWordPartial_mono_radius hr₁.le hRadius N _).trans ((hBound N t).trans ?_)
  have hExp : (S.energyGrowth+2*(C*μ))*(t:ℝ) ≤ growth*τ₀ := by
    calc
      _ = growth*(μ*(t:ℝ)) := by
        have he : (∑ i : Fin 3, d i*‖axis i‖/2) =
            (∑ i : Fin 3, (3*(C*R))*‖axis i‖/2)*μ := by
          rw [sum_mul]
          exact sum_congr rfl fun i _ => by dsimp only [d]; ring
        rw [hSg,he]
        dsimp only [growth]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hμt hGrowth
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp)
    (by have ht := t.property.1; positivity)).trans_eq (by dsimp only [A]; ring)

end ChaplyginBlowup.Seed
