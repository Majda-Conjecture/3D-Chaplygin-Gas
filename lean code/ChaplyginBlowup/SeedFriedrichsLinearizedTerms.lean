import ChaplyginBlowup.SoundFriedrichsTimeLinearization
import ChaplyginBlowup.SeedFriedrichsBlockRate
import ChaplyginBlowup.SoundJetFormula

/-! The exact time-linearized equation has the same symmetric
principal part as the original regularized equation. Its other
zero-order term is an ordinary bilinear product with the gradient
of the original state. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap Finset
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic

local notation "L²" => HilbertSpatialL2 AcousticFibre

private theorem soundMollifiedField_add_sub_ae (n : ℕ) (u w : List Space → L²)
    (l : List Space) :
    ∀ᵐ x ∂(volume : Measure Space),
      soundMollifiedField n (fun j => u j+w j) l x =
        soundMollifiedField n u l x+soundMollifiedField n w l x ∧
      soundMollifiedField n (fun j => u j-w j) l x =
        soundMollifiedField n u l x-soundMollifiedField n w l x := by
  let J := spatialMollifier (K := AcousticFibre) n
  have hAdd := soundMollifiedField_ae n (fun j => u j+w j) l
  have hSub := soundMollifiedField_ae n (fun j => u j-w j) l
  change ((J (u l+w l) : L²) : Space → AcousticFibre) =ᵐ[volume] _ at hAdd
  change ((J (u l-w l) : L²) : Space → AcousticFibre) =ᵐ[volume] _ at hSub
  rw [map_add] at hAdd
  rw [map_sub] at hSub
  filter_upwards [hAdd,hSub,Lp.coeFn_add (J (u l)) (J (w l)),Lp.coeFn_sub (J (u l)) (J (w l)),
    soundMollifiedField_ae n u l,soundMollifiedField_ae n w l] with x hp hm ha hs hu hw
  exact ⟨hp.symm.trans (ha.trans (congrArg₂ (· + ·) hu hw)),
    hm.symm.trans (hs.trans (congrArg₂ (· - ·) hu hw))⟩

set_option maxHeartbeats 6600000 in
private theorem friedrichsBilinear_polarization (n : ℕ) (e : Space)
    (u w : List Space → L²) (l k : List Space) :
    let J := spatialMollifier (K := AcousticFibre) n
    let U (j : List Space) := u j+w j
    let V (j : List Space) := u j-w j
    (1/2:ℝ) • (soundMollifiedMultiplier n U e l (J (U k))-
      soundMollifiedMultiplier n V e l (J (V k))) =
      soundMollifiedMultiplier n u e l (J (w k))+
        friedrichsBilinearProduct n (soundPrincipal e) w u l k := by
  intro J U V
  let P := soundMollifiedMultiplier n U e l (J (U k))
  let Q := soundMollifiedMultiplier n V e l (J (V k))
  let R := soundMollifiedMultiplier n u e l (J (w k))
  let S := friedrichsBilinearProduct n (soundPrincipal e) w u l k
  change (1/2:ℝ) • (P-Q) = R+S
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (1/2:ℝ) (P-Q),Lp.coeFn_sub P Q,Lp.coeFn_add R S,
    soundMollifiedMultiplier_ae n U e l (J (U k)),soundMollifiedMultiplier_ae n V e l (J (V k)),
    soundMollifiedMultiplier_ae n u e l (J (w k)),
    soundMollifiedField_ae n U k,soundMollifiedField_ae n V k,soundMollifiedField_ae n w k,
    friedrichsBilinearProduct_ae n (soundPrincipal e) w u l k,
    soundMollifiedField_add_sub_ae n u w l,soundMollifiedField_add_sub_ae n u w k]
    with x hScale hSub hAdd hP hQ hR hkP hkQ hkR hS hl hk
  rw [hScale]
  change (1/2:ℝ) • (P-Q) x = (R+S) x
  rw [hSub,hAdd]
  change (1/2:ℝ) • (P x-Q x) = R x+S x
  change P x = _ at hP
  change Q x = _ at hQ
  change R x = _ at hR
  change S x = _ at hS
  rw [hP,hQ,hR,hS,hkP,hkQ,hkR,hl.1,hl.2,hk.1,hk.2]
  simp only [map_add,map_sub,add_apply,sub_apply]
  module

def friedrichsLinearizedLowerTerm (n : ℕ) (i : Fin 3)
    (u w : List Space → L²) (l : List Space) : L² :=
  let e := axis i
  let R (p : List Space × List Space) :=
    friedrichsBilinearProduct n (soundPrincipal e) w u p.1 (p.2++[e])
  R ([],l)+((commutatorPartitions l).map R).sum

set_option maxHeartbeats 6500000 in
theorem linearizedFriedrichsSpatialDirection_split (n : ℕ) (i : Fin 3)
    (u w : List Space → L²) (l : List Space) :
    let e := axis i
    let J := spatialMollifier (K := AcousticFibre) n
    let B := soundMollifiedMultiplier n u e
    let W (j : List Space) := J (w (j++[e]))
    linearizedFriedrichsSpatialDirection n i u w l =
      B [] (W l)+spatialWeakCommutator B W l+friedrichsLinearizedLowerTerm n i u w l := by
  intro e J B W
  let R (p : List Space × List Space) :=
    friedrichsBilinearProduct n (soundPrincipal e) w u p.1 (p.2++[e])
  let U (j : List Space) := u j+w j
  let V (j : List Space) := u j-w j
  let P (p : List Space × List Space) := soundMollifiedMultiplier n U e p.1 (J (U (p.2++[e])))
  let Q (p : List Space × List Space) := soundMollifiedMultiplier n V e p.1 (J (V (p.2++[e])))
  let M (p : List Space × List Space) := B p.1 (W p.2)
  have hTerm (p : List Space × List Space) : (1/2:ℝ) • (P p-Q p) = M p+R p :=
    friedrichsBilinear_polarization n e u w p.1 (p.2++[e])
  have hSum (L : List (List Space × List Space)) :
      (1/2:ℝ) • ((L.map P).sum-(L.map Q).sum) = (L.map M).sum+(L.map R).sum := by
    induction L with
    | nil => simp
    | cons p L ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [add_sub_add_comm,smul_add,hTerm,ih]
      abel
  let L := commutatorPartitions l
  change (1/2:ℝ) • ((P ([],l)+(L.map P).sum)-(Q ([],l)+(L.map Q).sum)) =
    M ([],l)+(L.map M).sum+(R ([],l)+(L.map R).sum)
  rw [add_sub_add_comm,smul_add,hTerm,hSum]
  abel


theorem friedrichsLinearizedLowerTerm_coordinateProduct (n : ℕ) (i : Fin 3)
    (u w : List Space → L²) (l : List (Fin 3)) :
    friedrichsLinearizedLowerTerm n i u w (l.map axis) =
      ((derivativePartitions l).map fun p =>
        friedrichsBilinearProduct n (soundPrincipal (axis i)) w (fun j => u (j++[axis i]))
          (p.1.map axis) (p.2.map axis)).sum := by
  let P (j k : List Space) := friedrichsBilinearProduct n (soundPrincipal (axis i)) w u j (k++[axis i])
  let Q (j k : List (Fin 3)) := P (j.map axis) (k.map axis)
  change P [] (l.map axis)+((commutatorPartitions (l.map axis)).map fun p => P p.1 p.2).sum =
    ((derivativePartitions l).map fun p => Q p.1 p.2).sum
  rw [sum_derivativePartitions_principalTerm l Q,commutatorPartitions_map_eq,List.map_map] <;> rfl

set_option maxHeartbeats 4800000 in
theorem exists_soundFriedrichs_timeBlock_energyRate (b : ℕ) (hb : 3 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n (U : ℝ → List Space → L²) (t : ℝ),
      (∀ l e, IsSpatialWeakDerivative e (U t l) (U t (e::l))) →
      HasDerivAt (fun s => U s []) (soundFriedrichsTimeJet n (U t []) []) t →
      ∀ I : List (Fin 3),
      let W (s : ℝ) := soundFriedrichsTimeJet n (U s [])
      let E (s : ℝ) := soundCoordinateEnergy b (fun l => W s (l++I.map axis))
      let S := ∑ i : Fin 3, friedrichsDerivativeBlock b (U t) [i]
      let R := ∑ j ∈ range (b+1), ∑ J : Fin j → Fin 3, ∑ i : Fin 3,
        (‖friedrichsOuterCommutator n (U t) (W t) i (List.ofFn J) I‖+
          ‖friedrichsLinearizedLowerTerm n i (U t) (W t) ((List.ofFn J++I).map axis)‖)
      ∃ d : ℝ, HasDerivAt E d t ∧ d ≤ 2*(C*S)*E t+2*R*Real.sqrt (E t) := by
  obtain ⟨C,hC,hRate⟩ := exists_friedrichs_blockEnergy_of_terms b hb
  refine ⟨C,hC,?_⟩
  intro n U t hu hU I W E S R
  have hw := soundFriedrichsTimeJet_weakDerivative n (U t [])
  refine hRate n (U t) W t (fun i l => friedrichsLinearizedLowerTerm n i (U t) (W t) l) hu hw ?_ I
  intro l
  have hD := soundFriedrichsTimeJet_hasDerivAt_wordEnergy n hU hu l
  simpa only [linearizedFriedrichsSpatialDirection_split] using hD

end ChaplyginBlowup.Seed
