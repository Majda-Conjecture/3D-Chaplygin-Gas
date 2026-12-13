import ChaplyginBlowup.SoundProfileExpansion

/-! The quadratic source at an order of the actual Chaplygin ansatz
uses only already constructed profiles. The indexing follows the
finite-order recursion in the paper. -/

noncomputable section

open Finset
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

def profileLevelPairs (lo hi total : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc lo hi) ×ˢ (Icc lo hi)).filter (fun ij => ij.1+ij.2 = total)

def profileAngleDerivative (V : SoundProfile) (z : SpaceTime × ℝ) : SoundState :=
  fderiv ℝ V z (0,1)

def profileFastProduct (m : Space) (U W : SoundState) : SoundState :=
  ⟪m,U.fst⟫ • W-U.snd • soundExchange m W

def profileKnownForce (n : ℕ) (m : Space) (V : ℕ → SoundProfile) (z : SpaceTime × ℝ) :
    SoundState :=
  (∑ ij ∈ profileLevelPairs 1 (n-1) n, soundSpaceOperator (V ij.1 z) (profileSlowJet (V ij.2) z))+
    ∑ ij ∈ profileLevelPairs 2 (n-1) (n+1),
      profileFastProduct m (V ij.1 z) (profileAngleDerivative (V ij.2) z)

theorem profileKnownForce_congr {n : ℕ} {V W : ℕ → SoundProfile}
    (h : ∀ j, j < n → V j = W j) (m : Space) (z : SpaceTime × ℝ) :
    profileKnownForce n m V z = profileKnownForce n m W z := by
  unfold profileKnownForce
  congr 1
  all_goals
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ hij
    simp only [profileLevelPairs,mem_filter,mem_product,mem_Icc,Prod.fst,Prod.snd] at hij
    have hi : i < n := by omega
    have hj : j < n := by omega
    rw [h i hi,h j hj]

private theorem profileSlow_pairs {n N : ℕ} (hN : n ≤ N) :
    profileLevelPairs 1 N n = profileLevelPairs 1 (n-1) n := by
  ext p
  obtain ⟨i,j⟩ := p
  simp only [profileLevelPairs,mem_filter,mem_product,mem_Icc,Prod.fst,Prod.snd]
  omega

private theorem profileFast_pairs {n N : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) :
    profileLevelPairs 1 N (n+1) =
      insert (1,n) (insert (n,1) (profileLevelPairs 2 (n-1) (n+1))) := by
  ext p
  obtain ⟨i,j⟩ := p
  simp only [profileLevelPairs,mem_filter,mem_product,mem_Icc,Finset.mem_insert,
    Prod.mk.injEq,Prod.fst,Prod.snd]
  omega

set_option maxHeartbeats 2800000 in
/-- The full quadratic term of order (n) is the known source and
one explicit transverse transport term involving the current profile. -/
theorem profile_quadratic_order_eq {n N : ℕ} (hn : 2 ≤ n) (hN : n ≤ N)
    (m a : Space) (hPerp : ⟪m,a⟫ = 0) (V : ℕ → SoundProfile) (z : SpaceTime × ℝ)
    {f f' : ℝ} (hV : V 1 z = (f • a,0))
    (hD : profileAngleDerivative (V 1) z = (f' • a,0)) :
    (∑ ij ∈ profileLevelPairs 1 N n, soundSpaceOperator (V ij.1 z) (profileSlowJet (V ij.2) z)) +
      (∑ ij ∈ profileLevelPairs 1 N (n+1),
        profileFastProduct m (V ij.1 z) (profileAngleDerivative (V ij.2) z)) =
    profileKnownForce n m V z + ((⟪m,(V n z).fst⟫ • (f' • a),0) : SoundState) := by
  have hfirst : (1,n) ∉ insert (n,1) (profileLevelPairs 2 (n-1) (n+1)) := by
    simp only [Finset.mem_insert,Prod.mk.injEq,profileLevelPairs,mem_filter,mem_product,mem_Icc,
      Prod.fst,Prod.snd]
    omega
  have hsecond : (n,1) ∉ profileLevelPairs 2 (n-1) (n+1) := by
    simp only [profileLevelPairs,mem_filter,mem_product,mem_Icc,Prod.fst,Prod.snd]
    omega
  rw [profileSlow_pairs hN,profileFast_pairs hn hN,Finset.sum_insert hfirst,
    Finset.sum_insert hsecond]
  simp only [Prod.fst,Prod.snd,hV,hD]
  have h1 : profileFastProduct m (f • a,0) (profileAngleDerivative (V n) z) = 0 := by
    unfold profileFastProduct
    simp only [real_inner_smul_right,hPerp,mul_zero,zero_smul,sub_zero]
  have h2 : profileFastProduct m (V n z) (f' • a,0) =
      (⟪m,(V n z).fst⟫ • (f' • a),0) :=
    (soundFast_triangular m a hPerp (V n z) 0 f').2
  rw [h1,h2,zero_add]
  unfold profileKnownForce
  abel

end ChaplyginBlowup.Acoustic
