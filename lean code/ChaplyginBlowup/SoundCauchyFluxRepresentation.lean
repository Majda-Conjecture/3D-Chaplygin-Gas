import ChaplyginBlowup.SoundCauchyOrderedFlux
import ChaplyginBlowup.SoundBoundedMollifier

/-! The regularised flux jets are the finite physical Leibniz products
of the smoothed jets of that same state. -/

noncomputable section

open Filter MeasureTheory

namespace ChaplyginBlowup.Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre

theorem soundL2_coeFn_listSum {D : Type*} (s : List D) (u : D → H)
    (v : D → Space → AcousticFibre)
    (h : ∀ a ∈ s, (u a : Space → AcousticFibre) =ᵐ[volume] v a) :
    (((s.map u).sum : H) : Space → AcousticFibre) =ᵐ[volume] fun x => (s.map (v · x)).sum := by
  induction s with
  | nil =>
    change ((0 : H) : Space → AcousticFibre) =ᵐ[volume] (0 : Space → AcousticFibre)
    exact Lp.coeFn_zero AcousticFibre 2 volume
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (Lp.coeFn_add _ _).trans ((h a List.mem_cons_self).add
      (ih fun b hb => h b (List.mem_cons_of_mem a hb)))

set_option maxHeartbeats 8500000 in
theorem soundMollifiedFluxJet_ae_physical (n : ℕ) (u : List Space → H)
    (hu : ∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l))) (l : List (Fin 3)) :
    (soundMollifiedFluxJet n (u []) (l.map axis) : Space → AcousticFibre) =ᵐ[volume]
      fun x => soundPhysicalRHS l (fun j => soundBoundedMollifier n (u (j.map axis)) x) := by
  let U (x : Space) (j : List (Fin 3)) := soundBoundedMollifier n (u (j.map axis)) x
  have hU (j : List (Fin 3)) (x : Space) :
      spatialMollifierJetField n (j.map axis) (u []) x = U x j :=
    congrFun (spatialMollifierJetField_of_weakDerivatives n (j.map axis) u hu) x
  have hP (i : Fin 3) : let B := soundMollifiedCoefficientJet n i (u [])
      let W (j : List Space) := spatialMollifierJet n (j++[axis i]) (u [])
      (spatialWeakOrderedProduct B W (l.map axis) : Space → AcousticFibre) =ᵐ[volume]
        fun x => soundPhysicalDirection i l (U x) := by
    intro B W
    let Q (a b : List (Fin 3)) := B (a.map axis) (W (b.map axis))
    have hPart (a b : List (Fin 3)) : (Q a b : Space → AcousticFibre) =ᵐ[volume]
        fun x => soundJetProduct i a b (U x) := by
      have hA (x : Space) :
          orderedDerivative (a.map axis) (soundMollifiedCoefficientField n i (u [])) x =
            soundPrincipal (axis i) ((if a=[] then soundRest else 0)+U x a) := by
        cases a with
        | nil =>
          change soundMollifiedCoefficientField n i (u []) x = soundPrincipal (axis i) (soundRest+U x [])
          rw [soundMollifiedCoefficientField]
          rfl
        | cons a r =>
          rw [soundMollifiedCoefficientField_orderedDerivative n i (u []) (by simp),hU (a::r) x]
          simp only [List.cons_ne_nil,if_false,zero_add]
      have hW : (W (b.map axis) : Space → AcousticFibre) =ᵐ[volume] fun x => U x (b++[i]) := by
        have he : (b++[i]).map axis = b.map axis++[axis i] := by simp
        simp only [W,← he]
        exact (spatialMollifierJetField_ae n _ _).trans (Eventually.of_forall (hU (b++[i])))
      filter_upwards [soundMollifiedCoefficientJet_ae n i (u []) (W (b.map axis)) (a.map axis),hW]
        with x hx hx'
      change B (a.map axis) (W (b.map axis)) x = _
      rw [hx,hA x,hx']
      rfl
    rw [spatialWeakOrderedProduct_eq,spatialWeakCommutator,commutatorPartitions_map_eq,List.map_map]
    change (↑(Q [] l+((commutatorPartitions l).map fun p => Q p.1 p.2).sum) :
      Space → AcousticFibre) =ᵐ[volume] _
    exact (Lp.coeFn_add _ _).trans ((hPart [] l).add (soundL2_coeFn_listSum
      (commutatorPartitions l) (fun p => Q p.1 p.2) (fun p x => soundJetProduct i p.1 p.2 (U x))
      (fun p _ => hPart p.1 p.2)))
  rw [soundMollifiedFluxJet]
  apply (Lp.coeFn_fun_finsetSum _ _).trans
  filter_upwards [ae_all_iff.2 hP] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

end ChaplyginBlowup.Acoustic
