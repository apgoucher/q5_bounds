import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortActive
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathSupply

/-! # A decoded checked path row satisfies the sequence matrix

At the condition which sees the literal tag we recover the associated
index, its ground membership in the length, and the legal move. Equality
transports the ordered pair from that tag to the originally queried name.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
local notation "row" => HeadForcing.Normal.row
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt eqAt)
open private Short.replaceCode from Q5Bounds.Q5.Lower.Frontend.CodeHeadShortActive
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q i b η a Y X B F S T t x z : Fin n}
private theorem forceMem {u v : Fin 6} {σ : Fin 6 → Fin n}
    (h : Pf Γ (memAt w p (σ u) (σ v)) d) : Pf Γ (tr p w.carrier w.order σ (.mem u v)) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem movePair (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p x z) 512) (o : Pf Γ (pairAt w p i b z) (2^240)) :
    Pf Γ (pairAt w p i b x) (2^247) := by
  have h := C.A.symmetry vp eq
  let r := eqAt w p z x
  have j := Force.addContext Γ r
  have he : Pf (r :: Γ) (eqAt w p z x) 512 := get List.mem_cons_self
  have out := Short.replaceCode (w:=w) (x:=i) (y:=b) (C.A.map j)
    (Order.extra r vp) he (pad (Order.extra r o) (by decide))
  exact pad (out.inlineProof h) (by decide)

private theorem emit {σ : Fin 6 → Fin n}
    (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (idx : Pf Γ (memAt w p (σ 1) (σ 4)) (2^245))
    (mem : Pf Γ (memAt w p (σ 0) (σ 5)) (2^247))
    (o : Pf Γ (pairAt w p (σ 1) (σ 0) (σ 2)) (2^247)) :
    Pf Γ (tr p w.carrier w.order σ row) (2^247+3200) := by
  have h : Pf Γ (tr p w.carrier w.order σ (ordered 1 0 2)) (2^247) := by
    rw [show ordered (1:Fin 6) 0 2 = rename (three 1 0 2) (ordered 0 1 2) by rfl,
      reindex,SetArithmetic.three_map]
    exact o
  have tail := forceBoth (σ:=σ) (P:=.mem 0 5) (S:=ordered (1:Fin 6) 0 2) (d:=2^247)
    C.A C.O vp (.inr ⟨0,5,rfl⟩) .arrow (by decide +kernel) (forceMem (σ:=σ) (u:=0) (v:=5) mem) h
  exact forceBoth (σ:=σ) (P:=.mem 1 4) (S:=andF (.mem 0 5) (ordered (1:Fin 6) 0 2)) (d:=2^245)
    C.A C.O vp (.inr ⟨1,4,rfl⟩) .arrow (by decide +kernel) (forceMem (σ:=σ) (u:=1) (v:=4) idx) tail

theorem closeRow (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (parent : Pf Γ (checkAt t η) 512) (lt : Pf Γ (.mem a η) 168)
    (ck : Pf Γ (checkAt i a) 168) (mem : Pf Γ (memAt w p b X) (2^247))
    (eq : Pf Γ (eqAt w p x z) 512) (o : Pf Γ (pairAt w p i b z) (2^240))
    (T : Fin n) :
    Pf Γ (tr p w.carrier w.order (Fin.cases x (three T t X)) (ex (ex row))) (2^247+6200) := by
  have ix := Decide.Graph.realiseAt w p C.E C.pair C.zero C.uniq parent
    (pad lt (by decide)) (pad ck (by decide))
  have hit := Decide.childMember C.A vp ix
  have po := movePair C vp eq o
  let σ : Fin 4 → Fin n := Fin.cases x (three T t X)
  let ρ : Fin 5 → Fin n := Fin.cases i σ
  let α : Fin 6 → Fin n := Fin.cases b ρ
  have h := emit (σ:=α) C vp (pad hit (by decide)) mem po
  have h' := forceEx (φ:=row) (σ:=ρ) (i:=b) C.O vp .arrow (by decide +kernel) h
  exact forceEx (φ:=ex row) (σ:=σ) (i:=i) C.O vp .arrow (by decide +kernel) h'

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
