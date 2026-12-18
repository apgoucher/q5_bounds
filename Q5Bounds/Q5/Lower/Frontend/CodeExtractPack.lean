import Q5Bounds.Q5.Lower.Frontend.CodeExtractDecision
import Q5Bounds.Q5.Lower.Frontend.CodeSetExtractInput

/-! # Repacking two decided numbers with the original check name -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Site Pf K T named tr checkAt pad)
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open private Line.rename_comp Line.rename_and Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private witness from Q5Bounds.Q5.Lower.Frontend.CodeSetExtractInput

variable {n r d e : Nat} {Γ : List (HF.Formula n)} {u : HF.Formula 3}

def destination (σ : Fin 4 → Fin n) : Site n := ⟨σ 0,σ 1,σ 2⟩

private def Paid (Γ : List (HF.Formula n)) (v : HF.Formula n) (d : Nat) :=
  price v ≤ K → Pf Γ v d

private theorem offer {v : HF.Formula n} (h : Pf Γ v d) : Paid Γ v d :=
  fun _ => h

private theorem join {v z : HF.Formula n} (a : Paid Γ v d) (b : Paid Γ z e) :
    Paid Γ (andF v z) (max d e+24) := by
  intro room
  have sub : price v ≤ K ∧ price z ≤ K := by
    simp only [price,depth_and] at room ⊢
    omega
  exact (a sub.1).andI (b sub.2) room

private theorem put {σ : Fin r → Fin n} {v : HF.Formula (r+1)}
    (x : Fin n) (h : Paid Γ (rename (Fin.cases x σ) v) d) :
    Paid Γ (rename σ (ex v)) (d+12) := by
  intro room
  rw [price,depth_rename] at room
  apply witness σ x _ room
  apply h
  rw [depth_ex] at room
  rw [price,depth_rename]
  omega

private theorem putNumber {σ : Fin r → Fin n} {v : HF.Formula (r+1)} {x : Fin n}
    (a : Pf Γ (number x) T) (h : Paid Γ (rename (Fin.cases x σ) v) d) :
    Paid Γ (rename σ (someNat v)) (max T d+24+12) := by
  apply put x
  rw [Line.rename_and,Line.rename_number]
  exact join (offer a) h

private def testSlots : Fin 7 → Fin 10 :=
  Fin.cases 0 (Fin.cases 6 (Fin.cases 7 (Fin.cases 8 (three 1 2 3))))

private theorem written (σ : Fin 4 → Fin n) (a b x y z t : Fin n) (u : HF.Formula 3) :
    rename (Fin.cases t (Fin.cases x (Fin.cases y (Fin.cases z
      (Fin.cases a (Fin.cases b σ)))))) (rename testSlots (Restricted.test atomic u)) =
      tr (destination σ) t (three x y z) u := by
  rw [Line.rename_comp,Restricted.test,Line.Ground.renameTranslate]
  have slots : (Fin.cases t (Fin.cases x (Fin.cases y (Fin.cases z
      (Fin.cases a (Fin.cases b σ))))) ∘ testSlots) ∘ Restricted.slots = three x y z := by
    funext i
    repeat' first | rfl | exact Fin.elim0 i |
      refine Fin.cases ?_ ?_ i <;> clear i <;> try intro i
  rw [slots]
  rfl

private theorem memAt (σ : Fin r → Fin n) (i j : Fin r) :
    rename σ (.mem i j) = .mem (σ i) (σ j) := rfl

/-- Slots a,b are the bound and candidate. The input lives at σ 3. -/
theorem repack {σ : Fin 4 → Fin n} {a b x y z t : Fin n} (small : depth u ≤ 2^250)
    (na : Pf Γ (number a) T) (nb : Pf Γ (number b) T)
    (cx : Pf Γ (checkAt x a) T) (cy : Pf Γ (checkAt y b) T)
    (cz : Pf Γ (checkAt z (σ 3)) T)
    (nx : Pf Γ (named (destination σ) x) T) (ny : Pf Γ (named (destination σ) y) T)
    (nz : Pf Γ (named (destination σ) z) T)
    (vt : Pf Γ (Force.valid (destination σ) t) T)
    (h : Pf Γ (tr (destination σ) t (three x y z) u) (2^252)) :
    Pf Γ (rename σ (bothNat (checked u))) (2^252+288) := by
  have cost : price (rename σ (bothNat (checked u))) ≤ K := by
    have cap := checkedPrice small
    rw [price,depth_rename]
    unfold price at cap
    unfold K
    omega
  have out : Paid Γ (rename σ (bothNat (checked u))) (2^252+288) := by
    unfold bothNat
    refine putNumber (d:=2^252+252) nb (putNumber (d:=2^252+216) na ?_)
    unfold checked
    refine put (d:=2^252+204) z (put (d:=2^252+192) y
      (put (d:=2^252+180) x (put (d:=2^252+168) t ?_)))
    simp only [Line.rename_and]
    have test := written σ a b x y z t u
    unfold testSlots at test
    rw [test]
    simp only [Line.rename_comp,SetArithmetic.three_map,memAt]
    exact join (offer vt) (join (offer cx) (join (offer cy) (join (offer cz)
      (join (offer nx) (join (offer ny) (join (offer nz) (offer h)))))))
  exact out cost

end Q5Bounds.Frontend.SetProof.Search
end
