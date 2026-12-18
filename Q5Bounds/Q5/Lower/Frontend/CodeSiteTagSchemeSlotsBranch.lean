import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSlotsCore

/-! # The two intervals in the variable test

The second interval's upper bound is unnecessary. To recover its
lower bound, assume i<d+3 and replay the bounded comparison with the
tree for d+3 in the context giving the negative hypothesis.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open Trail (Fits Stage)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Probe.Logic.Special.Counter (Input Output Issue)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {L R c : Fin n} {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {α β γ : E}

open Probe.Logic.Special.Counter (chooseLabel)
open MatrixEval (E)
open MatrixEval.Coding (pair)
variable {goal : MatrixEval.P} {j : Nat} {o : Nat} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}

open DecoderArithmetic.Values (num succMap)
open MatrixEval.RejectPath
variable {x₁ y₁ x₂ y₂ d₁ d₂ d₃ : Fin n}

namespace Offset
theorem readShift {a b : Nat} (A : Base Γ)
    (l : Tree Γ st.slots ρ st.reg (.var a) x 3)
    (r : Tree Γ st.slots ρ st.reg (.var b) y 3)
    (h : Pf Γ (st.view ρ (.eq (.var b) (MatrixEval.Table.plus (.var a)
      (.lit (if k then 1 else 0))))) 0)
    (s : depth (st.view ρ (.eq (.var b) (MatrixEval.Table.plus (.var a)
      (.lit (if k then 1 else 0))))) ≤ 2^245) :
    Pf Γ (shift k x y) (2^234) := by
  cases k
  · let N := (HF.Formula.eq x y).imp .bot
    let i := Force.addContext Γ N
    have bad : Pf (N::Γ) .bot (2^233+30000) := by
      refine pad (withTree (Q:=.bot) (d:=2^233+50) (st:=st) (A.map i) (l.map i)
        (.zero (l.map i).numeric) (l.map i).numeric (by decide) (of_decide_eq_true rfl) ?_) (by decide)
      intro o Θ g e z
      let t := Force.comp i e
      have hv := carry t h
      rw [Stage.view,Line.rename_comp] at hv
      have eq := readEqual (st:=st) (A.map t) (r.map t) z hv
        (by rw [Stage.view,depth_rename] at s ⊢; exact s)
      have no : Pf Θ ((HF.Formula.eq (g x) (g y)).imp .bot) 0 := carry e (get List.mem_cons_self)
      exact pad (ap no (Order.AtRank.symm (by decide) (A.map t).eq eq)) (by decide)
    exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)
  · let N := (successor x y).imp .bot
    let i := Force.addContext Γ N
    let P := number x
    let j := Force.addContext (N::Γ) P
    let t := Force.comp i j
    have v : Pf (P::N::Γ) .bot (2^233+26000) := by
      refine Trail.nextNumber (Q:=.bot) (d:=2^233+25000) (A.map t)
        (x:=x) (AddSeed.get List.mem_cons_self) (of_decide_eq_true rfl) ?_
      intro o Θ g e z nz step
      let q := Force.comp t e
      refine pad (withTree (Q:=.bot) (d:=2^233+5000) (st:=st) (A.map q) (l.map q)
        (.next (.zero (l.map q).numeric) step) (AddSeed.pad nz (by decide)) (by decide)
        (of_decide_eq_true rfl) ?_) (by decide)
      intro k Ξ v u tree
      let w := Force.comp q u
      have hv := carry w h
      rw [Stage.view,Line.rename_comp] at hv
      have eq := readEqual (st:=st) (A.map w) (r.map w) tree hv
        (by rw [Stage.view,depth_rename] at s ⊢; exact s)
      have ans := moveNext (A.map w) ((succMap u step).enlarge (by decide) le_rfl) eq
      have no : Pf Ξ ((successor (v (g x)) (v (g y))).imp .bot) 0 :=
        carry (Force.comp e u) (get (p:=N) (.tail _ List.mem_cons_self))
      exact pad (ap no ans) (by decide)
    have bad := v.inlineProof ((l.map i).numeric.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
    exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

private theorem branch (v : Pf Γ (orF P Q) 0)
    (sm : depth (orF P Q) ≤ 2^245) (sq : depth (st.view ρ goal) ≤ 2^245)
    (l : Pf (P::Γ) (st.view ρ goal) d)
    (r : Pf (Q::Γ) (st.view ρ goal) d) : Pf Γ (st.view ρ goal) (d+24) := by
  let R := st.view ρ goal
  let N := R.imp .bot
  have u : Pf (N :: Γ) N 0 := get List.mem_cons_self
  have a : Pf (P :: N :: Γ) R d := l.weaken (by
    intro z g
    rcases List.mem_cons.mp g with rfl | j
    · exact List.mem_cons_self
    exact .tail _ (.tail _ j))
  have no := (ap (extra P u) a).impI
  have out := (extra N v).mp no
  have bad := u.mp ((r.impI.weaken (Θ:=N::Γ) (fun _ i => .tail _ i)).mp out)
  apply bad.impI.classical.enlarge
  · change depth ((P.imp .bot).imp Q) ≤ _ at sm
    simp only [N,R,price,depth,Strong.K] at sm ⊢
    omega
  omega

private theorem room (s : depth P ≤ 2^245) : price P ≤ Strong.K := by
  unfold price Strong.K
  omega

theorem readSlot {a b : Nat} (A : Base Γ)
    (v : Tree Γ st.slots ρ st.reg (.var a) x 3)
    (w : Tree Γ st.slots ρ st.reg (.var b) y 3)
    (lt : Tree Γ st.slots ρ st.reg (near k) (if k then d₂ else d₁) 5)
    (gt : Tree Γ st.slots ρ st.reg farEnd d₃ 4)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Slot Δ k d₁ d₂ d₃ x y → Fits Δ (st.view ρ goal) d) :
    Fits Γ (st.view ρ (.imp (TheoryCode.slots (.var 15) (.lit (if k then 1 else 0))
      (.var 16) (.var a) (.var b)) goal)) (d+2^235) := by
  let V := st.view ρ (.lt (.var a) (near k))
  let W := st.view ρ (.eq (.var b) (.var a))
  let E := st.view ρ (.lt (.var a) farEnd)
  let D := st.view ρ (.eq (.var b) (MatrixEval.Table.plus (.var a)
    (.lit (if k then 1 else 0))))
  let B := st.view ρ (.lt (.var a) (MatrixEval.Table.plus farEnd (.var 15)))
  let P := andF V W
  let Q := andF (E.imp .bot) (andF B D)
  let F := orF P Q
  change Fits Γ (F.imp (st.view ρ goal)) _
  intro s
  have cap : price (F.imp (st.view ρ goal)) ≤ Strong.K := by unfold price Strong.K;omega
  rw [depth] at s
  have sq : depth (st.view ρ goal) ≤ 2^245 := by omega
  have sf : depth (orF P Q) ≤ 2^245 := by change depth F ≤ _; omega
  have avail := Force.addContext Γ F
  have sizes := sf
  change depth ((P.imp .bot).imp Q) ≤ _ at sizes
  simp only [depth] at sizes
  have sp : depth P ≤ 2^245 := by omega
  have sr : depth Q ≤ 2^245 := by omega
  have res : Pf (F::Γ) (st.view ρ goal) (d+2^234+2^232) := by
    refine pad (branch (d:=d+2^234+2^231) (get List.mem_cons_self) sf sq ?_ ?_) (by omega)
    · let i := Force.comp avail (Force.addContext _ P)
      change depth (andF V W) ≤ _ at sp
      have cost := room sp
      rw [depth_and] at sp
      have h : Pf (P::F::Γ) (andF V W) 0 := get List.mem_cons_self
      let j := Force.addContext (P::F::Γ) V
      let e := Force.comp i j
      have inner := Tree.readLessLong (t:=st) (A.map e)
        ((v.map e).raise (by decide)) (lt.map e) (get List.mem_cons_self)
        (by change depth V ≤ _;omega)
      have root := inner.inlineProof (h.left cost)
      let q := Force.comp i (Force.addContext (P::F::Γ) W)
      have same := readEqual (st:=st) (A.map q) (w.map q)
        ((v.map q).raise (by decide)) (get List.mem_cons_self)
        (by change depth W ≤ _;omega)
      have eq := same.inlineProof (h.right cost)
      let X := HF.Formula.mem x (if k then d₂ else d₁)
      let u := Force.comp i (Force.comp (Force.addContext _ X)
        (Force.addContext _ (.eq y x)))
      have r := go u (.inl ⟨get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩) sq
      exact pad ((r.inlineProof (extra X eq)).inlineProof root) (by omega)
    · let i := Force.comp avail (Force.addContext _ Q)
      change depth (andF (E.imp .bot) (andF B D)) ≤ _ at sr
      have cost := room sr
      rw [depth_and,depth_and] at sr
      have h : Pf (Q::F::Γ) (andF (E.imp .bot) (andF B D)) 0 := get List.mem_cons_self
      let X := HF.Formula.mem x d₃
      let e := Force.comp i (Force.addContext _ X)
      have no : Pf (Q::F::Γ) (X.imp .bot) (2^230+5) := by
        have checked := Tree.checkLess (t:=st) (A.map e) (v.map e) (gt.map e)
          (AddSeed.get List.mem_cons_self) (by decide) (by decide)
          (by change depth E ≤ _;rw [depth] at sr;omega)
        exact (ap (extra X (h.left cost)) checked).impI.enlarge (of_decide_eq_true rfl) (by decide)
      have small : depth (andF B D) ≤ 2^245 := by rw [depth_and];omega
      have eq := (h.right cost).right (room small)
      let q := Force.comp i (Force.addContext _ D)
      have same := readShift (k:=k) (st:=st) (A.map q) (v.map q) (w.map q)
        (get List.mem_cons_self) (by change depth D ≤ _;omega)
      let H := X.imp .bot
      let u := Force.comp i (Force.comp (Force.addContext _ H) (Force.addContext _ (shift k x y)))
      have r := go u (.inr ⟨get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩) sq
      exact pad ((r.inlineProof (extra H (same.inlineProof eq))).inlineProof no) (by omega)
  exact res.impI.enlarge (max_le le_rfl cap) (by omega)

end Offset

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
