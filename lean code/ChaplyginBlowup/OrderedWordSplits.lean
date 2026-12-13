import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Prod

/-! Splitting an ordered derivative word by its positions retains the
order in both subwords and bijectively enumerates their independent entries. -/

open Finset
namespace ChaplyginBlowup

theorem orderedWord_compl_card {m : ℕ} (s : Finset (Fin m)) : sᶜ.card = m-s.card := by
  rw [Finset.card_compl,Fintype.card_fin]

def splitOrderedWord {m : ℕ} (s : Finset (Fin m)) (ι : Type*) :
    (Fin m → ι) ≃ (Fin s.card → ι) × (Fin (m-s.card) → ι) :=
  let a := (s.orderIsoOfFin rfl).toEquiv
  let b := ((sᶜ).orderIsoOfFin (orderedWord_compl_card s)).toEquiv.trans
    (Equiv.subtypeEquivRight fun _x => Finset.mem_compl)
  let e := (Equiv.sumCongr a b).trans (Equiv.sumCompl fun x => x ∈ s)
  (e.symm.arrowCongr (Equiv.refl ι)).trans (Equiv.sumArrowEquivProdArrow _ _ ι)

theorem splitOrderedWord_fst {m : ℕ} (s : Finset (Fin m)) {ι : Type*}
    (w : Fin m → ι) (j : Fin s.card) :
    (splitOrderedWord s ι w).1 j = w (s.orderEmbOfFin rfl j) := rfl

theorem splitOrderedWord_snd {m : ℕ} (s : Finset (Fin m)) {ι : Type*}
    (w : Fin m → ι) (j : Fin (m-s.card)) :
    (splitOrderedWord s ι w).2 j = w ((sᶜ).orderEmbOfFin (orderedWord_compl_card s) j) := rfl

end ChaplyginBlowup
