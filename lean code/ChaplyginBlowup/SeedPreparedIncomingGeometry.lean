import ChaplyginBlowup.SeedHistoryTransverseReadout
import ChaplyginBlowup.SeedPreparedFiniteHistoryData
import ChaplyginBlowup.SeedPhaseNormalTimeGrade

/-! Read the phase, longitudinal polarization and support from the
actual prefix of a prepared finite construction. -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ChaplyginBlowup.Seed
open Acoustic

theorem PreparedFiniteSeedHistory.incoming_transverse_geometry
    {X τ μ speed A Q At Qt B R P r M Mt : ℝ} {N k : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
    {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K) :
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := w.v z.1 z.2
    let W (z : SpaceTime) : SoundState := (v z,(w.ρ z.1 z.2)⁻¹)
    0 < T → k ≤ N → ∀ (ini before : ℕ → SoundProfile) (L : SpaceTime → SoundState)
      (κ : SpaceTime × ℝ → Space) (U : SoundProfile) (J J' : Set Space),
    ini 2 = P₂ → FiniteProfileConstruction T Angle.period W m ini k before →
    (∀ i < k, V i = before i) → V k = (fun e => before k e+L e.1+(κ e,0)) →
    ClosedProfileStepEquations T Angle.period k W L m before κ U J J' →
    IsCompact J → IsCompact J' → (∀ t ∈ Icc 0 T, ∀ x ∉ J, L (t,x) = 0) →
    ContDiffOn ℝ ∞ W S ∧ ContDiffOn ℝ ∞ m S ∧ (∀ z ∈ S, m z ≠ 0) ∧
      (∀ z ∈ S, ‖m z‖^2 ∈ Icc P⁻¹ P) ∧
      (∀ z ∈ O, materialDerivative v m z = -(velocityJacobian v z).adjoint (m z)) ∧
      (∀ e ∈ Ω, ∃ l : ℝ, (before k e).fst = l • m e.1) ∧
      IsCompact (K ∪ J ∪ J') ∧ ∀ i ∈ Finset.Icc 1 k, ∀ t ∈ Icc 0 T,
        ∀ x ∉ K ∪ J ∪ J', ∀ θ, before i ((t,x),θ) = 0 := by
  intro T S O Ω v W hT hk ini before L κ U J J' eq₂ prev early cur step hJ hJ' off
  obtain ⟨_,par,⟨_,_,_,_,_,_,_,den,_⟩,_,_,_,hW,hφ,hm,_,_,_,geo,_,_,sm,_,_,_,_,_,range,_,_,_,hK,family,_⟩ := data
  have hn (z) (hz : z ∈ S) := (geo z hz).2.1
  have hc (z) (hz : z ∈ S) : (W z).snd ≠ 0 :=
    inv_ne_zero (((by norm_num : (0:ℝ) < 1/2).trans_le (den ⟨z.1,hz.1⟩ z.2).1).ne')
  have inc := FiniteProfileConstruction.incoming_longitudinal prev hT Angle.period_pos hW.snd hm hc hn
    (eq₂.symm ▸ sm) (by
      intro e he
      rw [eq₂]
      exact ⟨_,par e he⟩)
  refine ⟨hW,hm,hn,range,?_,inc.2,(hK.union hJ).union hJ',?_⟩
  · intro z hz
    have os : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
    have rate := seedPhaseNormal_closed_material hT hφ hW.fst hm
      (fun y hy => ⟨(geo y hy).1,(geo y hy).2.2⟩) z (os hz)
    rwa [fderivWithin_of_mem_nhds (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz) os)] at rate
  · intro i hi t ht x hx θ
    obtain ⟨lo,top⟩ := Finset.mem_Icc.mp hi
    have sv := (family i (Finset.mem_Icc.mpr ⟨lo,top.trans hk⟩)).2.2 t ht x
      (fun p => hx (Or.inl (Or.inl p))) θ
    rcases top.lt_or_eq with lt | rfl
    · rw [← early i lt]
      exact sv
    have sl := off t ht x (fun p => hx (Or.inl (Or.inr p)))
    have sk := step.2.1 t ht x (fun p => hx (Or.inr p)) θ
    rw [cur] at sv
    change before i ((t,x),θ)+L (t,x)+(κ ((t,x),θ),0) = 0 at sv
    rw [sl,sk] at sv
    change before i ((t,x),θ)+0+0 = 0 at sv
    simpa only [add_zero] using sv

end ChaplyginBlowup.Seed
