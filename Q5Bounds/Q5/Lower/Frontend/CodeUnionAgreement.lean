import Q5Bounds.Q5.Lower.Frontend.CodeUnion
import Q5Bounds.Q5.Lower.Frontend.CodeInputCongruence
import Q5Bounds.Q5.Lower.Frontend.CodeOrderTransport

/-! # A bounded set predicate is invariant under changes of representatives -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawSeparate
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx up lower)

open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
  {x y z a b t w : Idx F}

open SetProof.Order (eqRefl eqSymm eqTrans eqMem closed EqEnv)
open private Order.Input.refl Order.Input.symm Order.Input.trans Order.Input.member from
  Q5Bounds.Q5.Lower.Frontend.CodeInputCongruence
open private Line.read_imp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

def laws := [Order.eqRefl,Order.eqSymm,Order.eqTrans,Order.eqMem]

def Laws (Γ : Assumptions F) (d : Nat) : Prop :=
  ∀ p ∈ laws, Deduction Γ (ambient p Fin.elim0) 16000 d

theorem startLaws : Laws context 14140 := by
  intro p hp
  simp only [laws,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Order.Input.refl Quot.Input.pairsAtContext (by decide) (by decide)
  · exact Order.Input.symm Quot.Input.pairsAtContext (by decide) (by decide)
  · exact Order.Input.trans Quot.Input.pairsAtContext (by decide) (by decide)
  · exact Order.Input.member Quot.Input.pairsAtContext (by decide) (by decide)

theorem Laws.lift (h : Laws Γ d) (s : Kind) : Laws (liftHyps s Γ) (d+1) := by
  intro p hp
  have a := (h p hp).lift s
  rw [shift] at a
  have he : (fun i : Fin 0 => (Fin.elim0 i : Raw F).weakenFree s) = Fin.elim0 :=
    funext fun i => i.elim0
  rwa [he] at a

theorem Laws.weaken (h : Laws Γ d) (q : Form F) : Laws (q :: Γ) (d+1) :=
  fun p hp => (h p hp).weaken q

variable {n : Nat}
def atArg (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (x : Idx F) : Form F :=
  ambient P (Fin.cases (nm x) (nm ∘ σ))

theorem argRank (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (x : Idx F)
    (h : depth P ≤ 100) : formulaRank (atArg P σ x) ≤ 418 :=
  (ambientCost P _).trans (by omega)

theorem argShift (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (x : Idx F) :
    (atArg P σ x).weakenFree Kind.raw = atArg P (up ∘ σ) (up x) := by
  rw [atArg,shift,atArg]
  exact congrArg (ambient P) (funext (Fin.cases rfl fun _ => rfl))

def matrix (n : Nat) := HF.Formula.eq (0 : Fin (n+2)) 1 :: laws.map (closed (n+2))

def slots (σ : Fin n → Idx F) (x y : Idx F) : Fin (n+2) → Raw F :=
  Fin.cases (nm x) (Fin.cases (nm y) (nm ∘ σ))

def selectArg (n : Nat) (i : Fin (n+2)) : Fin (n+1) → Fin (n+2) :=
  Fin.cases i (fun k => k.succ.succ)

theorem readAt (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (x y : Idx F)
    (i : Fin (n+2)) (t : Idx F) (h : slots σ x y i = nm t) :
    Line.read (SetArithmetic.rename (selectArg n i) P) (slots σ x y) = atArg P σ t := by
  rw [Line.read_rename,Line.read_ambient,atArg]
  exact congrArg (ambient P) (funext (Fin.cases h fun _ => rfl))

/-- A small fixed rank suffices for the whole Separation proof. -/
abbrev sepK := 32768

theorem changeArg (P : HF.Formula (n+1)) (small : depth P ≤ 100)
    (i j : Fin (n+2)) (e : Deriv (matrix n) (.eq i j) sepK 5) :
    Deriv (matrix n) ((SetArithmetic.rename (selectArg n i) P).imp
      (SetArithmetic.rename (selectArg n j) P)) sepK 1274 := by
  have h : EqEnv (matrix n) :=
    ⟨.tail _ (.head _),.tail _ (.tail _ (.head _)),
      .tail _ (.tail _ (.tail _ (.head _))),.tail _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
  have agree : Order.AtRank.Agree sepK (matrix n) (selectArg n i) (selectArg n j) 10 := by
    refine Fin.cases ⟨e.enlarge le_rfl (by decide),Order.AtRank.symm (by decide) h e⟩ ?_
    intro s
    have r := Order.AtRank.refl (k:=sepK) (by decide) h s.succ.succ
    exact ⟨r.enlarge le_rfl (by decide),r.enlarge le_rfl (by decide)⟩
  exact (Order.AtRank.congr h P (by unfold sepK; omega) _ _ agree (by decide)).enlarge
    le_rfl (by omega)

def Live (Γ : Assumptions F) (σ : Fin n → Idx F) :=
  ∀ i, Deduction Γ (guard (nm (σ i))) 100 0

theorem supply (l : Laws Γ d) (len : d ≤ 15000) (σ : Fin n → Idx F) (h : Live Γ σ)
    (gx : Deduction Γ (guard (nm x)) 100 100) (gy : Deduction Γ (guard (nm y)) 5961 100)
    (e : Deduction Γ (ep x y) 100 1) : Supply Γ (slots σ x y) (matrix n) sepK 15000 := by
  constructor
  · refine Fin.cases (gx.enlarge (by decide) (by decide))
      (Fin.cases (gy.enlarge (by decide) (by decide)) ?_)
    intro i
    exact (h i).enlarge (by decide) (by decide)
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [Line.read_ambient]
      change Deduction Γ (RawEventualHeredity.nameEquality (nm x) (nm y)) _ _
      rw [Quot.Move.eqAt]
      exact e.enlarge (by decide) (by decide)
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    rw [closed,Line.read_rename,Line.read_ambient,
      show slots σ x y ∘ (Fin.elim0 : Fin 0 → Fin (n+2)) = Fin.elim0 from
        funext fun i => i.elim0]
    exact (l _ hq).enlarge (by decide) len

theorem agreement (P : HF.Formula (n+1)) (small : depth P ≤ 100)
    {σ : Fin n → Idx F} (a : Supply Γ (slots σ x y) (matrix n) sepK 15000) :
    Deduction Γ ((atArg P σ x).imp (atArg P σ y)) sepK 16274 ∧
    Deduction Γ ((atArg P σ y).imp (atArg P σ x)) sepK 16274 := by
  have h : EqEnv (matrix n) :=
    ⟨.tail _ (.head _),.tail _ (.tail _ (.head _)),
      .tail _ (.tail _ (.tail _ (.head _))),.tail _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
  have u : Deriv (matrix n) (.eq 0 1) sepK 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (by decide) le_rfl
  have f := (changeArg P small 0 1 (u.enlarge le_rfl (by decide))).transport le_rfl a
  have r := (changeArg P small 1 0 (Order.AtRank.symm (by decide) h u)).transport le_rfl a
  rw [Line.read_imp,readAt P σ x y 0 x rfl,readAt P σ x y 1 y rfl] at f r
  exact ⟨f,r⟩

end Q5Bounds.Frontend.SetProof.RawSeparate
end
