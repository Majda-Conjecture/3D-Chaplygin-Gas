import ChaplyginBlowup.PhaseGraphTimeDerivatives

/-! Expand repeated applications of the normalized time operator into
ordinary time and angle derivatives of one actual profile. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

local notation "dₜ" => ((1,0):SpaceTime)
local notation "dₚ" => (((1,0),0):SpaceTime × ℝ)
local notation "dθ" => ((0,1):SpaceTime × ℝ)

private abbrev PhaseTerm := (SpaceTime → ℝ) × List Bool

private def phaseTimeStep (r : ℝ) (φ : SpaceTime → ℝ) (p : PhaseTerm) : List PhaseTerm :=
  [(fun z => r*directional dₜ p.1 z,p.2),
    (fun z => r*p.1 z,false::p.2), (fun z => directional dₜ φ z*p.1 z,true::p.2)]

/-- Coefficients depend on physical coordinates, and each word records
ordinary time or angle derivatives. -/
def phaseTimeJetTerms (r : ℝ) (φ : SpaceTime → ℝ) : ℕ → List PhaseTerm
  | 0 => [((fun _ => 1),[])]
  | q+1 => (phaseTimeJetTerms r φ q).flatMap (phaseTimeStep r φ)

theorem phaseTimeJetTerms_length (r : ℝ) (φ : SpaceTime → ℝ) (q : ℕ) :
    (phaseTimeJetTerms r φ q).length = 3^q := by
  have hCount (l : List PhaseTerm) : (l.flatMap (phaseTimeStep r φ)).length = 3*l.length := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      simp only [List.flatMap_cons,List.length_append,phaseTimeStep,List.length_cons,List.length_nil,ih]
      omega
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [phaseTimeJetTerms,hCount,ih,pow_succ,mul_comm]

theorem phaseTimeJetTerms_regular {O : Set SpaceTime} (hO : IsOpen O)
    (r : ℝ) {φ : SpaceTime → ℝ} (hφ : ContDiffOn ℝ ∞ φ O) (q : ℕ) :
    ∀ p ∈ phaseTimeJetTerms r φ q, ContDiffOn ℝ ∞ p.1 O ∧ p.2.length ≤ q := by
  induction q with
  | zero =>
    intro p hp
    have he : p = ((fun _ : SpaceTime => (1:ℝ)),[]) := by
      simpa only [phaseTimeJetTerms,List.mem_singleton] using hp
    subst p
    exact ⟨contDiffOn_const,le_rfl⟩
  | succ q ih =>
    intro p hp
    obtain ⟨b,hb,hStep⟩ := List.mem_flatMap.mp hp
    obtain ⟨hC,hW⟩ := ih b hb
    simp only [phaseTimeStep,List.mem_cons,List.not_mem_nil,or_false] at hStep
    rcases hStep with h | h | h
    · subst p
      exact ⟨contDiffOn_const.mul (directional_contDiffOn hO dₜ hC),hW.trans (Nat.le_succ _)⟩
    · subst p
      exact ⟨contDiffOn_const.mul hC,Nat.succ_le_succ hW⟩
    · subst p
      exact ⟨(directional_contDiffOn hO dₜ hφ).mul hC,Nat.succ_le_succ hW⟩

def phaseTimeJetDirections (I : List Bool) : List (SpaceTime × ℝ) :=
  I.map (fun b => if b then dθ else dₚ)

set_option maxHeartbeats 14500000 in
theorem phaseScaledTimeOperator_iterate_eq_jetTerms {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Set SpaceTime} (hO : IsOpen O)
    (r : ℝ) {φ : SpaceTime → ℝ} (hφ : ContDiffOn ℝ ∞ φ O)
    {F : SpaceTime × ℝ → E} (hF : ContDiffOn ℝ ∞ F (O ×ˢ (univ : Set ℝ))) (q : ℕ) :
    EqOn ((phaseScaledTimeOperator r φ)^[q] F)
      (fun w => ((phaseTimeJetTerms r φ q).map (fun p =>
        p.1 w.1 • orderedDerivative (phaseTimeJetDirections p.2) F w)).sum)
      (O ×ˢ (univ : Set ℝ)) := by
  let Ω := O ×ˢ (univ : Set ℝ)
  let op := phaseScaledTimeOperator (E := E) r φ
  let ev (p : PhaseTerm) (w : SpaceTime × ℝ) :=
    p.1 w.1 • orderedDerivative (phaseTimeJetDirections p.2) F w
  have hΩ : IsOpen Ω := hO.prod isOpen_univ
  have hStep (p : PhaseTerm) (hp : ContDiffOn ℝ ∞ p.1 O) (w : SpaceTime × ℝ) (hw : w ∈ Ω) :
      op (ev p) w = ((phaseTimeStep r φ p).map (fun b => ev b w)).sum := by
    let V := orderedDerivative (phaseTimeJetDirections p.2) F
    have hV : DifferentiableAt ℝ V w :=
      ((orderedDerivative_contDiffOn hΩ (phaseTimeJetDirections p.2) hF).contDiffAt
        (hΩ.mem_nhds hw)).differentiableAt (by simp)
    have hC := (hp.contDiffAt (hO.mem_nhds hw.1)).differentiableAt (by simp)
    have hA := hC.hasFDerivAt.comp w (fst ℝ SpaceTime ℝ).hasFDerivAt
    have hDer (d : SpaceTime × ℝ) :
        directional d (ev p) w = p.1 w.1 • directional d V w+directional d.1 p.1 w.1 • V w := by
      change fderiv ℝ ((p.1 ∘ (Prod.fst : SpaceTime × ℝ → SpaceTime)) • V) w d = _
      rw [(hA.smul hV.hasFDerivAt).fderiv,add_apply,smul_apply,smulRight_apply,comp_apply] <;> rfl
    change r • directional dₚ (ev p) w+directional dₜ φ w.1 • directional dθ (ev p) w = _
    rw [hDer,hDer]
    change r • (p.1 w.1 • directional dₚ V w + directional dₜ p.1 w.1 • V w) +
      directional dₜ φ w.1 • (p.1 w.1 • directional dθ V w + directional (0:SpaceTime) p.1 w.1 • V w) =
        (r*directional dₜ p.1 w.1) • V w +
        ((r*p.1 w.1) • directional dₚ V w + ((directional dₜ φ w.1*p.1 w.1) • directional dθ V w + 0))
    simp only [directional,map_zero,zero_smul,add_zero,smul_add,smul_smul]
    module
  have hFlat (l : List PhaseTerm) (w : SpaceTime × ℝ) :
      ((l.flatMap (phaseTimeStep r φ)).map (fun b => ev b w)).sum =
        (l.map (fun p => ((phaseTimeStep r φ p).map (fun b => ev b w)).sum)).sum := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
  have hOpSum (l : List PhaseTerm) (w : SpaceTime × ℝ) (hw : w ∈ Ω)
      (hC : ∀ p ∈ l, ContDiffOn ℝ ∞ p.1 O) :
      op (fun z => (l.map (fun p => ev p z)).sum) w = (l.map (fun p => op (ev p) w)).sum := by
    have hD (p : PhaseTerm) (hp : p ∈ l) : DifferentiableAt ℝ (ev p) w :=
      ((((hC p hp).comp (fst ℝ SpaceTime ℝ).contDiff.contDiffOn (fun z hz => hz.1)).smul
        (orderedDerivative_contDiffOn hΩ _ hF)).contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
    change r • directional dₚ (fun z => (l.map (fun p => ev p z)).sum) w+
      directional dₜ φ w.1 • directional dθ (fun z => (l.map (fun p => ev p z)).sum) w = _
    rw [directional_list_sum l ev dₚ w hD,directional_list_sum l ev dθ w hD]
    have hLinear (s : List PhaseTerm) :
        r • (s.map (fun p => directional dₚ (ev p) w)).sum+
          directional dₜ φ w.1 • (s.map (fun p => directional dθ (ev p) w)).sum =
          (s.map (fun p => op (ev p) w)).sum := by
      induction s with
      | nil => simp
      | cons p s ih =>
        simp only [List.map_cons,List.sum_cons,smul_add,add_add_add_comm,ih]
        rfl
    exact hLinear l
  induction q with
  | zero => intro w hw; simp [phaseTimeJetTerms,phaseTimeJetDirections,orderedDerivative]
  | succ q ih =>
    intro w hw
    let l := phaseTimeJetTerms r φ q
    have hC (p : PhaseTerm) (hp : p ∈ l) := (phaseTimeJetTerms_regular hO r hφ q p hp).1
    have h₁ := directional_congr hΩ dₚ ih hw
    have h₂ := directional_congr hΩ dθ ih hw
    simp only [Function.iterate_succ_apply',phaseTimeJetTerms]
    change op ((op^[q]) F) w = ((l.flatMap (phaseTimeStep r φ)).map (fun p => ev p w)).sum
    have he : op ((op^[q]) F) w = op (fun z => (l.map (fun p => ev p z)).sum) w := by
      change r • directional dₚ ((op^[q]) F) w+directional dₜ φ w.1 • directional dθ ((op^[q]) F) w = _
      rw [h₁,h₂] <;> rfl
    rw [he,hOpSum l w hw hC,hFlat l w]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    exact hStep p (hC p hp) w hw

end ChaplyginBlowup.Acoustic
