import ChaplyginBlowup.SoundCauchyOrderedFlux
import ChaplyginBlowup.WeakSobolevCommutatorProduct
import ChaplyginBlowup.OrderedPartitionCombinatorics

/-! In the nonlinear commutator each factor already has one spatial
derivative. The high-order derivative budget therefore multiplies a
fixed fifth-order budget, uniformly in the smoothing scale. -/

noncomputable section

open Finset Filter MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre

private theorem norm_sum_list_le_of_bound {ι : Type*} (s : List ι)
    (F : ι → H) (B : ℝ) (h : ∀ i ∈ s, ‖F i‖ ≤ B) :
    ‖(s.map F).sum‖ ≤ (s.length:ℝ)*B := by
  induction s with
  | nil => simp
  | cons i s ih =>
    have h₁ := h i (List.mem_cons_self ..)
    have h₂ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    apply (norm_add_le _ _).trans
    linarith only [h₁,h₂]

set_option maxHeartbeats 12000000 in
theorem exists_soundMollifiedCommutator_tame :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : List Space → H)
      (I : List (Fin 3)) (hu : ∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l)))
      {L M : ℝ}, 0 < L →
      (∀ k ≤ 5, spatialWordMaximum u k ≤ L) →
      (∀ k ≤ max 5 I.length, spatialWordMaximum u k ≤ M) →
      ‖soundMollifiedCommutator n (u []) (I.map axis)‖ ≤
        (2:ℝ)^I.length*C*(∑ i : Fin 3, ‖soundPrincipal (axis i)‖)*(M*L) := by
  obtain ⟨C,hC,hProduct⟩ := exists_spatialWord_productBound_twoEndpoints
    (K := AcousticFibre) (L := AcousticFibre) (E := AcousticFibre)
  refine ⟨C,hC,?_⟩
  intro n u I hu L M hL hLow hHigh
  let m := max 4 (I.length-1)
  have hm : 4 ≤ m := le_max_left _ _
  have hm' : m+1 ≤ max 5 I.length := by dsimp only [m]; omega
  let D (a : Fin 3) (l : List Space) := spatialMollifierJet n (l++[axis a]) (u [])
  let d (a : Fin 3) (l : List Space) := spatialMollifierJetField n (l++[axis a]) (u [])
  have hWeak (a : Fin 3) (l : List Space) (e : Space) :
      IsSpatialWeakDerivative e (D a l) (D a (e::l)) := by
    simpa only [D,List.cons_append] using spatialMollifierJet_weakDerivative n (l++[axis a]) e (u [])
  have hRep (a : Fin 3) (l : List Space) : (D a l : Space → AcousticFibre) =ᵐ[volume] d a l :=
    spatialMollifierJetField_ae n _ _
  have hWord (a : Fin 3) {b : ℕ} {B : ℝ} (hB : ∀ k ≤ b+1, spatialWordMaximum u k ≤ B)
      (k : ℕ) (hk : k ≤ b) : spatialWordMaximum (D a) k ≤ B := by
    apply Finset.sup'_le
    intro w _
    let W := List.ofFn w ++ [a]
    have hW : W.length = k+1 := by simp [W]
    have hM := norm_weakWord_le_maximum u W.get
    rw [List.ofFn_get] at hM
    have hD : D a ((List.ofFn w).map axis) = spatialMollifier n (u (W.map axis)) := by
      simp only [D,W,List.map_append,List.map_singleton,spatialMollifierJet_eq_of_weakDerivatives n u hu]
    rw [hD]
    exact (spatialMollifier_norm_apply_le n _).trans (hM.trans
      (hB _ (by rw [hW]; omega)))
  let P (i : Fin 3) := soundPrincipal (axis i)
  let B (i : Fin 3) := C*‖P i‖*(M*L)
  have hM : 0 ≤ M := (spatialWordMaximum_nonneg u 0).trans (hHigh _ (Nat.zero_le _))
  have hB (i : Fin 3) : 0 ≤ B i := by dsimp only [B]; positivity
  let F (i : Fin 3) (p : List (Fin 3) × List (Fin 3)) :=
    soundMollifiedCoefficientJet n i (u []) (p.1.map axis) (D i (p.2.map axis))
  have hTerm (i : Fin 3) (p : List (Fin 3) × List (Fin 3))
      (hp : p ∈ commutatorPartitions I) : ‖F i p‖ ≤ B i := by
    obtain ⟨J,K⟩ := p
    cases J with
    | nil => simp [commutatorPartitions] at hp
    | cons a J =>
      have hLen := derivativePartitions_length (List.mem_filter.mp hp).1
      change (a::J).length+K.length = I.length at hLen
      have hSum : J.length+K.length ≤ m := by
        simp only [List.length_cons] at hLen
        dsimp only [m]
        omega
      have hProd := hProduct (d a) (D a) (D i)
        (fun l => spatialMollifierJetField_smooth n (l++[axis a]) (u []))
        (fun l j x => spatialMollifierJetField_fderiv n (l++[axis a]) (axis j) (u []) x)
        (b := 4) (mA := m) (mU := m) (r := J.length) (s := K.length)
        le_rfl hm (by omega) (by omega) (by omega) (by omega)
        (fun l _ => hRep a l) (fun l _ e => hWeak a l e) (fun l _ e => hWeak i l e)
        hL hL (hWord a (b := 4) hLow) (hWord i (b := 4) hLow)
        (hWord a (b := m) (fun k hk => hHigh k (hk.trans hm')))
        (hWord i (b := m) (fun k hk => hHigh k (hk.trans hm'))) J.get K.get (P i)
      let f (x : Space) := P i (d a (J.map axis) x) (D i (K.map axis) x)
      have hLp : MemLp f 2 volume ∧ lpNorm f 2 volume ≤ B i := by
        simpa only [f,B,List.ofFn_get,mul_comm L M,max_self] using hProd
      have hEq : (F i (a::J,K) : Space → AcousticFibre) =ᵐ[volume] f := by
        filter_upwards [soundMollifiedCoefficientJet_ae n i (u []) (D i (K.map axis))
          ((a::J).map axis)] with x hx
        change soundMollifiedCoefficientJet n i (u []) ((a::J).map axis) (D i (K.map axis)) x =
          P i (d a (J.map axis) x) (D i (K.map axis) x)
        rw [hx,soundMollifiedCoefficientField_orderedDerivative n i (u []) (by simp)]
        simp only [P,d,List.map_cons,spatialMollifierJetField_append_singleton]
      rw [Lp.norm_def,eLpNorm_congr_ae hEq,toReal_eLpNorm hLp.1.1]
      exact hLp.2
  have hCoeff (i : Fin 3) :
      ‖spatialWeakCommutator (soundMollifiedCoefficientJet n i (u [])) (D i) (I.map axis)‖ ≤
        (2:ℝ)^I.length*B i := by
    rw [spatialWeakCommutator,commutatorPartitions_map,List.map_map]
    change ‖((commutatorPartitions I).map (F i)).sum‖ ≤ _
    refine (norm_sum_list_le_of_bound _ _ _ (hTerm i)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (hB i)
    have hCount : (commutatorPartitions I).length ≤ 2^I.length := by
      unfold commutatorPartitions
      exact (List.length_filter_le ..).trans_eq (derivativePartitions_card I)
    exact_mod_cast hCount
  rw [soundMollifiedCommutator]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hCoeff i).trans ?_)
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply le_of_eq
  dsimp only [B,P]
  ring

end ChaplyginBlowup.Acoustic
