import Q5Bounds.Q5.Lower.Frontend.CodeHeadRows

/-! # Introducing and eliminating a tagged row at its actual condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Power.Recode (positive positiveMap positiveSize consequence consequenceMap consequenceSize)
open Decide
open Atoms.EqLogic (activeDepth included carryIncl)
open Order.Compose (sub)
variable {u c q0 : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Search.Reflection.Operation.Forward.Joint
namespace Normal
open private Power.Recode.descend from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerSound
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

theorem Sheet.sound (h : Sheet Γ w q0 y u H z) (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (vt : Pf Γ (Force.valid w t) 512) (a : Pf Γ (Atoms.EqLogic.active w t b z) 512) :
    Pf Γ (consequence w q0 y u t b) (2^240+700) := by
  have sz := (consequenceSize w q0 y u t b).trans (by decide : 100 ≤ 430)
  refine pad (h.table.readAt (d:=2^240+537) a sz ?_) (by decide)
  intro m Δ f i c r ord mark _ row
  rw [consequenceMap]
  have test' : Hit Δ (test (w.map f) (f q0) (f y) (f u) r) 51 := by
    unfold BoundedName.Test.atRow rows at row
    dsimp only at row
    rw [testMap] at row
    exact row
  have cost := Order.room ((consequenceSize (w.map f) (f q0) (f y) (f u) (f t) (f b)).trans (by decide))
  refine read (d:=2^240+25) test' cost ?_
  intro j Ξ g k x a s o tag vs _ act pos
  rw [consequenceMap]
  have v' := carryValid (comp i k) vt
  exact Power.Recode.descend (r:=g r) (x:=x) (a:=g c) (c:=a)
    (E.map (comp i k)) (O.map (comp i k)) v'
    (carry k mark) o (carry k ord) tag vs act pos

/-- The row bound depends on the ambient name and the forcing carrier.
It is chosen before the name of the subset to be represented. -/
def Space (Γ : List (HF.Formula n)) (w : Site n) (u H : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x s c r, Pf Δ (Force.valid (w.map f) s) 512 →
    Pf Δ (Atoms.EqLogic.active (w.map f) s x (f u)) 512 →
    Pf Δ (doubleton s s c) 0 → Pf Δ (op x c r) 0 → Pf Δ (.mem r (f H)) (2^240)

theorem Space.map (h : Space Γ w u H) (i : Force.extend f Γ Δ) :
    Space Δ (w.map f) (f u) (f H) := fun j => h (comp i j)

private theorem persist (A : Foundation.Data Γ w) (h : Fin n)
    (vs : Pf Γ (Force.valid w s) 512) (p : Pf Γ (memAt w s x y) Decide.H) :
    Pf Γ (positive w h s x y) (Decide.H+16) := by
  let W := w.map Fin.succ
  let V := Force.valid W 0
  let R := edge W 0 h.succ
  let L := edge W 0 s.succ
  let Δ := L :: R :: V :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ :=
    fun _ a => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem a)))
  have v : Pf Δ V 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have l : Pf Δ L 512 := get List.mem_cons_self
  have u := lower (A.map i) (carryValid i vs) v l (carryMem i p)
  apply u.impI.impI.impI.allI.enlarge _ (by decide)
  have r := positiveSize w h s x y
  simp only [Power.Recode.positive,V,L,R,W,price,depth,K] at r ⊢
  omega

theorem Sheet.write (h : Sheet Γ w q0 y u H z) (O : Force.Preorder Γ w)
    (A : Foundation.Data Γ w) (pair : Order.pairLaw n ∈ Γ) (R : Space Γ w u H)
    (vs : Pf Γ (Force.valid w s) 512) (sq : Pf Γ (edge w s q0) Decide.H)
    (act : Pf Γ (Atoms.EqLogic.active w s x u) 512)
    (p : Pf Γ (memAt w s x y) Decide.H) :
    Pf Γ (Atoms.EqLogic.active w s x z) (Decide.H+512) := by
  let C := doubleton s.succ s.succ 0
  let P := op x.succ.succ 1 0
  let Δ := C :: Γ.map (rename Fin.succ)
  let Ξ := P :: Δ.map (rename Fin.succ)
  have i := Order.added C Γ
  have j := Order.added P Δ
  have g := comp i j
  have b : Pf Ξ (doubleton s.succ.succ s.succ.succ 1) 0 :=
    carry j (get (u:=C) List.mem_cons_self)
  have o : Pf Ξ P 0 := get List.mem_cons_self
  have v := carryValid g vs
  have a := carryActive g act
  have l := R g _ _ 1 0 v a b o
  have po := carry g (persist A q0 vs p)
  rw [positiveMap] at po
  have ok := (h.map g).put (d:=Decide.H+16) (r:=0) (c:=1)
    (pad l (by decide)) (pad o (by decide)) (pad b (by decide))
    (pad v (by decide)) (pad (carryEdge g sq) (by decide)) (pad a (by decide)) po
  have e := Graph.entryIntro o ok
  have r := Filter.activateAt v v (pad (ap ((O.map g).refl _) v) (by decide))
    b e (by decide)
  have sz := (activeDepth w s x z).trans (by decide : _ ≤ 430)
  have a' := (Order.makePairs (Graph.carryPair i pair) x.succ 0).exE
    (q:=rename Fin.succ (Atoms.EqLogic.active w s x z)) (e:=Decide.H+256)
    (by rw [Line.rename_comp]; exact pad r (by decide))
    (of_decide_eq_true rfl) (Order.room (by rw [depth_rename]; exact sz))
  exact pad ((Atoms.Equation.makeSet pair s s).exE a' (of_decide_eq_true rfl)
    (Order.room sz)) (by decide)
end Normal

end Q5Bounds.Frontend.SetProof.HeadForcing
end
