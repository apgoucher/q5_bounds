import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionName

/-! # Inserting a legal row into the selected path name -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Site Pf edge checkAt pad ap carry comp carryValid carryEdge)
open GraphKit (depth depth_rename)
open DC.First
open HeadForcing.Dependent (Link)
open HeadForcing.Dependent.Transition (pairAt link)
open Search.Reflection.Operation.Forward.Joint
open Hierarchy.FirstHead (renameAtomic)
open Order.Compose (Goal done)
open Atoms.EqLogic (active memAt)
open private Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q i a b z r c η Y B F S H T : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

theorem put (h : Name Γ w η q Y B F S H T) (l : Pf Γ (.mem r H) d)
    (o : Pf Γ (op z c r) d) (tag : Pf Γ (doubleton p p c) d)
    (v : Pf Γ (Force.valid w p) d) (low : Pf Γ (edge w p q) d)
    (lt : Pf Γ (.mem a η) d) (chk : Pf Γ (checkAt i a) d)
    (pr : Pf Γ (pairAt w p i b z) d) (go : Pf Γ (nextAt w p i b Y B F S) d) :
    Pf Γ (.mem r T) (d+272) := by
  have row : Order.Compose.Goal Γ (fields w η q Y B F S r z c p a i b) (d+168) := by
    unfold fields
    exact ((done go).leftRight ((done pr).leftRight ((done o).leftRight ((done tag).leftRight
      ((done v).leftRight ((done low).leftRight ((done lt).leftRight (done chk)))))))).raise
      (by omega)
  have ok : Order.Compose.Goal Γ (clause w η q Y B F S r) (d+240) := by
    unfold clause
    refine Order.Compose.Goal.witness (d:=d+228) z ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+216) c ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+204) p ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+192) a ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+180) i ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+168) b ?_
    rw [fieldsMap]
    exact row
  rw [←evalRow] at ok
  exact pad (h.put (e:=d+240) l (ok ((depth_rename ..).le.trans
    (test.size.trans (by decide))))) (by omega)

theorem activate (h : Name Γ w η q Y B F S H T) (l : Pf Γ (.mem r H) d)
    (o : Pf Γ (op z c r) 0) (tag : Pf Γ (doubleton p p c) 0)
    (v : Pf Γ (Force.valid w p) 512) (low : Pf Γ (edge w p q) d)
    (lt : Pf Γ (.mem a η) d) (chk : Pf Γ (checkAt i a) d)
    (pr : Pf Γ (pairAt w p i b z) d) (go : Pf Γ (nextAt w p i b Y B F S) d)
    (O : Force.Preorder Γ w) : Pf Γ (Atoms.EqLogic.active w p z T) (max d (2^240)+512) := by
  let D := max d (2^240)
  have small : d ≤ D := le_max_left ..
  have u := put (d:=D) h (pad l small) (pad o (Nat.zero_le _)) (pad tag (Nat.zero_le _))
    (pad v (by unfold D; omega)) (pad low small) (pad lt small) (pad chk small)
    (pad pr small) (pad go small)
  have x := Decide.Graph.entryIntro o u
  exact pad (Filter.activateAt v v (pad (ap (O.refl _) v) (by decide))
    tag x (by unfold D; omega)) (by unfold D; omega)

/-- Both slots of the tag are built at p, after seeing the chosen
index and value. The bound is the only input that predates them. -/
theorem write (h : Name Γ w η q Y B F S H T)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (pair : Order.pairLaw n ∈ Γ)
    (v : Pf Γ (Force.valid w p) 512) (low : Pf Γ (edge w p q) d)
    (lt : Pf Γ (.mem a η) d) (chk : Pf Γ (checkAt i a) d)
    (pr : Pf Γ (pairAt w p i b z) d) (go : Pf Γ (nextAt w p i b Y B F S) d)
    (room : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c r, Pf Δ (doubleton (f p) (f p) c) 0 → Pf Δ (op (f z) c r) 0 →
        Pf Δ (.mem r (f H)) d) :
    Pf Γ (Link w p T i b) (max d (2^244)+1400) := by
  let C := doubleton p.succ p.succ 0
  let P := op z.succ.succ 1 0
  let Δ := C :: Γ.map (rename Fin.succ)
  let Ξ := P :: Δ.map (rename Fin.succ)
  have j := Order.added C Γ
  have l := Order.added P Δ
  have g := comp j l
  have c : Pf Ξ (doubleton p.succ.succ p.succ.succ 1) 0 :=
    carry l (Force.get (u:=C) List.mem_cons_self)
  have o : Pf Ξ P 0 := Force.get List.mem_cons_self
  have pr' := carryAt g pr
  rw [SetArithmetic.three_map] at pr'
  have go' := carry g go
  rw [nextMap] at go'
  have r := activate (carryName h g) (room g 1 0 c o) o c
    (carryValid g v) (carryEdge g low) (carry g lt) (Decide.carryCheck g chk) pr' go' (O.map g)
  have sz := (Atoms.EqLogic.activeDepth w p z T).trans (by decide : _ ≤ 430)
  have ac := (Order.makePairs (Decide.Graph.carryPair j pair) z.succ 0).exE
    (q:=rename Fin.succ (Atoms.EqLogic.active w p z T)) (e:=max d (2^240)+512)
    (by rw [Line.rename_comp]; exact r)
    (of_decide_eq_true rfl) (Order.room (by rw [depth_rename]; exact sz))
  have act := (Atoms.Equation.makeSet pair p p).exE (q:=Atoms.EqLogic.active w p z T) ac
    (of_decide_eq_true rfl) (Order.room sz)
  exact pad (link A O v pr (Decide.childMember A v act)) (by unfold Force.T; omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
