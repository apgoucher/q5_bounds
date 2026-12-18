import Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareData
import Q5Bounds.Q5.Lower.Frontend.CodeSetForceDown
import Q5Bounds.Q5.Lower.Frontend.CodePreparedBlock

/-! # Closing the eleven ground witnesses at a common condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Line.Ground (premise readout)
open Force
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open private Line.rename_ex Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m a b d : Nat} {Γ : List (HF.Formula n)}
    {w : Site n} {p z : Fin n} {σ : Fin 7 → Fin n}

/-- The six fresh names are followed by the checked input.
The root index occupies both positions in the verifier test. -/
def row : Fin 8 → Fin 7 := Fin.cases 3 (Fin.cases 6 Fin.castSucc)

def siteAt (w : Site n) := rename (three w.carrier w.order w.names) Link.orderF
def inputAt (x z : Fin n) := rename (three x z z) GraphKit.Checks.formula
def goal (z : Fin n) := rename (fun _ => z) (Prepare.eleven Prepare.prepared)

private def fields (w : Site n) (p z : Fin n) (σ : Fin 7 → Fin n) : Fin 12 → Fin n :=
  Fin.cases p (Fin.cases w.carrier (Fin.cases w.order (Fin.cases w.names
    (Fin.cases (σ 6) (Fin.snoc (σ ∘ Fin.castSucc) z)))))

private theorem test (w : Site n) (p z : Fin n) (σ : Fin 7 → Fin n) (u : HF.Formula 8) :
    rename (fields w p z σ) (Prepare.forced u) = tr w p (σ ∘ row) u := by
  rw [Prepare.forced,Line.rename_comp,Restricted.test,Line.Ground.renameTranslate]
  have e : fields w p z σ ∘ Link.rowFields Fin.castSucc ∘ Restricted.slots =
      σ ∘ row := by
    funext i
    repeat' first | rfl | exact Fin.elim0 i |
      refine Fin.cases ?_ ?_ i <;> clear i <;> try intro i
  rw [Function.comp_assoc,e]
  rfl

private def Part (Γ : List (HF.Formula n)) (u : HF.Formula n) (d a : Nat) :=
  price u ≤ K → Pf Γ u (d+a)

private theorem one {u : HF.Formula n} (h : Pf Γ u d) : Part Γ u d 0 :=
  fun _ => h

private theorem both {u v : HF.Formula n} (h : Part Γ u d a) (g : Part Γ v d b) :
    Part Γ (andF u v) d (max a b+24) := by
  intro room
  have sm : price u ≤ K ∧ price v ≤ K := by
    simp only [price,depth_and] at room ⊢
    omega
  exact pad ((h sm.1).andI (g sm.2) room) (by omega)

private def Closing (Γ : List (HF.Formula n)) (f : Fin m → Fin n)
    (u : HF.Formula m) (k d : Nat) := price u ≤ k → Deriv Γ (rename f u) k d

variable {k : Nat}

private theorem wrap {u : HF.Formula (m+1)} {f : Fin (m+1) → Fin n}
    (h : Closing Γ f u k d) : Closing Γ (f ∘ Fin.succ) (ex u) k (d+12) := by
  intro room
  have sub : price u ≤ k := by
    rw [price,depth_ex] at room
    unfold price
    omega
  have cap : price (rename (f ∘ Fin.succ) (ex u)) ≤ k := by
    rwa [price,depth_rename]
  rw [Line.rename_ex] at cap ⊢
  apply Deriv.exI (f 0) _ cap
  rw [Line.rename_comp,show atSlot (f 0) ∘ Fin.cases 0 (Fin.succ ∘ f ∘ Fin.succ) = f
    from funext (Fin.cases rfl fun _ => rfl)]
  exact h sub

private theorem closeWitness {r : Nat} {u : HF.Formula (r+m)} {f : Fin (r+m) → Fin n}
    (h : Closing Γ f u k d) :
    Closing Γ (f ∘ shiftSlots r m) (telescope r m u) k (d+m*12) := by
  induction m generalizing d with
  | zero => exact h
  | succ m ih =>
    rw [telescope,show d+(m+1)*12 = d+12+m*12 by omega]
    exact ih (wrap h)

/-- Introduce all witnesses from one assignment of their fresh slots. -/
theorem closeBlock {r : Nat} {u : HF.Formula (r+m)} {f : Fin (r+m) → Fin n}
    (h : Deriv Γ (rename f u) k d) (hp : price (telescope r m u) ≤ k) :
    Deriv Γ (rename (f ∘ shiftSlots r m) (telescope r m u)) k (d+m*12) :=
  closeWitness (r:=r) (m:=m) (f:=f) (u:=u) (Γ:=Γ) (d:=d) (k:=k) (fun _ => h) hp

private theorem blockEleven (u : HF.Formula 12) :
    telescope 1 11 u = Prepare.eleven u := rfl

private theorem finish {f : Fin 12 → Fin n} {u : HF.Formula 12}
    (a : Part Γ (rename f u) d 168) (h : price (Prepare.eleven u)+128 ≤ K) :
    Pf Γ (rename (fun _ => f 11) (Prepare.eleven u)) (d+300) := by
  have b : Closing Γ f u K (d+168) := by
    intro room
    exact a (by rwa [price,depth_rename])
  have c := closeWitness (r:=1) (m:=11) b
  have e : f ∘ shiftSlots 1 11 = (fun _ => f 11) :=
    funext (Fin.cases rfl fun i => i.elim0)
  rw [blockEleven,e] at c
  exact pad (c ((Nat.le_add_right _ 128).trans h)) (by omega)

theorem pack (site : Pf Γ (siteAt w) d) (input : Pf Γ (inputAt (σ 6) z) d)
    (ok : Pf Γ (valid w p) d) (live : ∀ i, Pf Γ (named w (σ i)) d)
    (check : Pf Γ (tr w p (σ ∘ row) (premise Line.acceptable)) d)
    (out : Pf Γ (tr w p (σ ∘ row) readout) d) :
    Pf Γ (goal z) (d+300) := by
  refine finish (f:=fields w p z σ) (u:=Prepare.prepared) ?_ Prepare.blockPrice
  simp only [Prepare.prepared,Prepare.fixedNames,Prepare.rowNames,Line.rename_and,test]
  rw [Prepare.site,Prepare.checked,Line.rename_comp,Line.rename_comp,SetArithmetic.three_map,
    SetArithmetic.three_map]
  have fixed := both (one (live 6)) (both (one (live 0)) (both (one (live 1)) (one (live 2))))
  have extra := both (one (live 3)) (both (one (live 4)) (one (live 5)))
  exact both (one site) (both (one input) (both (one ok)
    (both fixed (both extra (both (one check) (one out))))))

end Q5Bounds.Frontend.SetProof.Prepared
end
