import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankListing

/-! # Using the two levels from the retained graph

We need the old level L itself after the family premises have been
installed. The general FamilySite.Use interface hides the two indices
from its caller. Here the continuation names all three old slots.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Order.Compose (renLevel levelDepth)
open FamilySite (Basis Data above)
open GraphKit.Orders (regularF carrierF)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

def Use (Γ : List (HF.Formula n)) (w : Site n) (κ L b : Fin n)
    (q : HF.Formula n) (d : Nat) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ W M, Data Δ (w.map f) W (f κ) (f L) (f b) M → Pf Δ (rename f q) d

private theorem install (a : Basis Γ w κ L b)
    (s : Pf Γ (.mem W κ) 24) (t : Pf Γ (numbers W) 48) (l : Pf Γ (level b M) 0)
    (body : Use Γ w κ L b q d) : Pf Γ q (8192+d) := by
  let A := regularF κ :: level κ L :: regularF b :: HF.Formula.mem κ b ::
    Order.describes carrierF w.carrier b :: rename (two w.names b) GraphKit.NameTests.nameSet :: Γ
  have sub : ∀ p ∈ Γ, p ∈ A :=
    fun _ j => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ j)))))
  have e := Atoms.EqLogic.keep sub
  have k := a.ground.map e
  have u : Data A w W κ L b M :=
    ⟨⟨k,get List.mem_cons_self,get (.tail _ List.mem_cons_self)⟩,
     ⟨k,get (.tail _ (.tail _ List.mem_cons_self)),pad (l.weaken sub) (by decide)⟩,
     s.weaken sub,get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),t.weaken sub,
     get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))),
     get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))⟩
  have r := body e W M u
  rw [renameId] at r
  apply r.supplyAll le_rfl
  intro p j
  simp only [A,List.mem_cons] at j
  rcases j with rfl | rfl | rfl | rfl | rfl | rfl | i
  · exact a.regular
  · exact a.levelAt
  · exact a.last
  · exact a.rise
  · exact a.carrier
  · exact a.names
  exact get i

theorem atLevels (a : Basis Γ w κ L b) (low : Pf Γ (FamilySite.above κ) 8192)
    (high : Pf Γ (ex (level b.succ 0)) 8192)
    (size : price q + 64 ≤ K) (body : Use Γ w κ L b q d) :
    Pf Γ q (8192+d+96) := by
  let p := andF (.mem 0 κ.succ) (numbers 0)
  let r := level b.succ.succ 0
  let Δ := p :: Γ.map (rename Fin.succ)
  have i := Order.added p Γ
  have j := Order.added r Δ
  have s : price (FamilySite.above κ)+64 ≤ K := by
    have v := numbersDepth (0 : Fin (n+1))
    rw [price,FamilySite.above,depth_ex,depth_and,depth]; unfold K; omega
  have sp : price p ≤ K := by
    rw [price,FamilySite.above,depth_ex] at s
    unfold p price
    omega
  have sr : price (ex r) + 64 ≤ K := by
    have v := levelDepth b.succ.succ 0
    rw [price,depth_ex]; unfold r K; omega
  have sn : price (rename Fin.succ q)+64 ≤ K := by rw [price,depth_rename]; exact size
  have y : Pf Δ p 0 := get List.mem_cons_self
  have e := comp i j
  have run : Use (r :: Δ.map (rename Fin.succ)) (w.map (Fin.succ ∘ Fin.succ)) κ.succ.succ L.succ.succ b.succ.succ
      (rename Fin.succ (rename Fin.succ q)) d := by
    intro m Θ g u W M z
    rw [Line.rename_comp,Line.rename_comp]
    exact body (f:=g ∘ (Fin.succ ∘ Fin.succ)) (comp e u) W M z
  have h := install (M:=0) (W:=1) (a.map e) (carry j (y.left sp))
    (pad (carryNumbers j (y.right sp)) (by decide)) (get List.mem_cons_self) run
  have v := carry i high
  rw [Line.rename_ex,renLevel] at v
  have ret := v.exE (q:=rename Fin.succ q) h sr sn
  exact pad (low.exE (q:=q) ret s size) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
