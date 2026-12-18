import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRestBuild
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableReadGuard

/-! # Comparing terms after decoding their rows in the common table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad ap carry)
open SetArithmetic (rename three)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Trail (Stage Fits Small)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MatrixEval (E P Op)
open DecoderArithmetic.Values (num)
open Prepared.Tag.Scheme (labelAt pairAt litTree)
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_prod
  Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a b x y z h r w i j : Fin n}

open Row.MP.Witness.Reach (Base)
open GuardRewrite (Bi)
open Row.Propositional (law)

namespace Compare

def kind (less : Bool) : Kind := if less then .lt else .eq
def test (less : Bool) : P := if less then .lt (.var 9) (.var 10) else .eq (.var 9) (.var 10)
def rel (less : Bool) (u v : Fin n) : HF.Formula n := if less then .mem u v else .eq u v
def stack (less : Bool) : E :=
  if less then MatrixEval.Coding.pair (.lit 0) (.var 7) else .var 7

theorem read (less : Bool) (A : Base Γ) (rx : Register t f 9 x)
    (ry : Register t f 10 y) (nx : AddSeed.Pf Γ (number x) 512)
    (ny : AddSeed.Pf Γ (number y) 512) :
    Reads Γ (rel less x y) (t.view f (test less)) (2^234) := by
  have l : Tree Γ t.slots f t.reg (.var 9) x 3 := .reg rx nx
  have r : Tree Γ t.slots f t.reg (.var 10) y 3 := .reg ry ny
  let U := rel less x y
  let V := t.view f (test less)
  intro size
  change depth V ≤ _ at size
  have dp : depth U ≤ 1 := by cases less <;> exact of_decide_eq_true rfl
  have hr : price (U.imp V) ≤ K := by rw [price,depth];unfold K;omega
  have hl : price (V.imp U) ≤ K := by rw [price,depth];unfold K;omega
  let left := Force.addContext Γ U
  let right := Force.addContext Γ V
  have u : Pf (U::Γ) V (2^230) := by
    cases less
    · exact Tree.checkEq (t:=t) (A.map left) (l.map left) (r.map left)
        (AddSeed.get List.mem_cons_self) (by decide) (by decide) size
    · exact Tree.checkLess (t:=t) (A.map left) (l.map left) (r.map left)
        (AddSeed.get List.mem_cons_self) (by decide) (by decide) size
  have v : Pf (V::Γ) U (2^233) := by
    cases less
    · exact pad (Prepared.Tag.Scheme.Offset.readEqual (st:=t) (A.map right)
        (l.map right) ((r.map right).raise (by decide)) (Strong.get List.mem_cons_self) size)
        (by decide)
    · exact pad (Tree.readLess (t:=t) (A.map right)
        (l.map right) (r.map right) (Strong.get List.mem_cons_self) size) (by decide)
  exact Bi.ofProofs (u.impI.enlarge (max_le le_rfl hr) (by decide))
    (v.impI.enlarge (max_le le_rfl hl) (by decide))

def outcomes (less : Bool) : P :=
  MatrixEval.Table.both (.both
    (MatrixEval.Table.t (.var 5) (stack less) (.var 9))
    (.both (MatrixEval.Table.t (.var 6) (stack less) (.var 10))
      (.iff (MatrixEval.Table.yes (.var 8)) (test less))))

theorem avoids (less : Bool) {j : Nat} (h : 7 ≠ j) : Probe.Calc.avoids j (stack less) := by
  cases less
  · exact h
  · exact ⟨trivial,h⟩

theorem emit (less : Bool) (B : Frame Γ good W L l M v c t f)
    (rx : Register t f 5 x) (ry : Register t f 6 y)
    (rb : Register t f 8 b) (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0)
    (na : AddSeed.Pf Γ (number a) 0) (nb : Pf Γ (number b) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (one : AddSeed.Pf Γ (numeralF w 1) 0)
    (hs : Tree Γ t.slots f t.reg (stack less) a 16)
    (src : Pf Γ ((kind less).two W x y a b w) 2201) :
    Fits Γ (t.view f (outcomes less)) (2^237) := by
  refine Fits.pad (B.child (d:=2^236) (by decide : 0 ≤ 1) (pad nx (by decide))
    (na.enlarge (by decide) (by decide)) src (((kind less).secondSize ..).trans (by decide)) ?_)
    (by decide)
  intro Θ e left next su nu
  refine Fits.pad ((B.map e).child (d:=2^235) (by decide : 0 ≤ 1)
    (Row.MP.numMap e (pad ny (by decide))) ((num e na).enlarge (by decide) (by decide))
    next (((kind less).relationSize ..).trans (by decide)) ?_) (by decide)
  intro Ξ j right truth sv nv
  have g := Force.comp e j
  have B' := B.map g
  have U := B'.push 1 (show 4 < 9 by decide)
  have V := U.push 0 (show 4 < 10 by decide)
  let f' := Fin.succ ∘ (Fin.succ ∘ f)
  let f'' : Fin (m+2) → Fin (n+2) := fun i => Fin.cases 0 (fun j => Fin.cases 1 f' j) i
  let t' := (t.push 9).push 10
  have old {k} {i : Fin n} (r : Register t f k i) (a₁ : k ≠ 9) (a₂ : k ≠ 10) :
      Register t' f'' k i.succ.succ :=
    ((r.map (Fin.succ ∘ Fin.succ)).push 1 a₁).push 0 a₂
  have ta : Tree Ξ t'.slots f'' t'.reg (stack less) a.succ.succ 16 :=
    ((hs.map g).install 1 (avoids less (by decide : 7 ≠ 9))).install 0
      (avoids less (by decide : 7 ≠ 10))
  have ru : Register t' f'' 9 1 := ⟨.there .here,rfl,rfl⟩
  have rv : Register t' f'' 10 0 := ⟨.here,rfl,rfl⟩
  have l := carry j left
  rw [entryMap] at l
  have wa := V.write (by decide : 0 ≤ 1)
    (.reg (old rx (by decide) (by decide)) (Row.MP.numMap g nx).arithmetic) ta
    (.reg ru (num j (AddSeed.pad nu (by decide)))) (by decide : 5 ≠ 11)
    (avoids less (by decide : 7 ≠ 11)) (by decide : 9 ≠ 11) l
  have wb := V.write (by decide : 0 ≤ 1)
    (.reg (old ry (by decide) (by decide)) (Row.MP.numMap g ny).arithmetic) ta
    (.reg rv (AddSeed.pad nv (by decide))) (by decide : 6 ≠ 11)
    (avoids less (by decide : 7 ≠ 11)) (by decide : 10 ≠ 11) right
  have rb' := readYes B'.base (old rb (by decide) (by decide)) (Row.MP.numMap g nb).arithmetic
    (num g nw) (Index.liftNum g one)
  have pred := read less B'.base ru rv (num j (AddSeed.pad nu (by decide)))
    (AddSeed.pad nv (by decide))
  have relEq : (kind less).relation b.succ.succ (1 : Fin (n+2)) 0 w.succ.succ =
      law (.eq b.succ.succ w.succ.succ) (rel less 1 0) := by cases less <;> rfl
  change Pf Ξ ((kind less).relation b.succ.succ 1 0 w.succ.succ) 0 at truth
  rw [relEq] at truth
  have eq := (rb'.iff pred).apply truth (by cases less <;> exact of_decide_eq_true rfl)
  have body := Stage.both wa (Stage.both (q:=.iff (MatrixEval.Table.yes (.var 8)) (test less))
    wb eq)
  exact (Stage.pick (j:=9) B'.lim (su.map j) (Stage.pick (j:=10) U.lim sv body)).pad
    (by decide)

end Compare

open MatrixEval.Coding (pair)
variable {d k : Nat}

def prior (k : Nat) (W x y a b : Fin n) (i : Fin (k+5)) :=
  if i.val = k then b else
  if i.val = k+1 then a else
  if i.val = k+2 then y else
  if i.val = k+3 then x else W

/-- After the last coding operation the four registers are unchanged and
all numeric slots are available for instantiating the local law. -/
theorem guarded {p : P} {gs : List (Guard (k+5))}
    (ok : ordered gs) (len : gs.length = k) (bound : k ≤ 25)
    (run : ∀ {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
      {t : Stage C m} {f : Fin m → Fin n} {L l M v c : Fin n} (τ : Fin (k+5) → Fin n),
      Frame Γ good (τ ⟨k+4,by omega⟩) L l M v c t f →
      Register t f 5 (τ ⟨k+3,by omega⟩) → Register t f 6 (τ ⟨k+2,by omega⟩) →
      Register t f 7 (τ ⟨k+1,by omega⟩) → Register t f 8 (τ ⟨k,by omega⟩) →
      Built Γ τ 0 → supplied Γ τ gs → Fits Γ (t.view f p) (2^238)) :
    Check good (MatrixEval.Table.two p) (2^242) := by
  refine Check.pad (binary (d:=2^239) ?_) (by decide)
  intro n m Γ C t f W L l M v c B x y a b rx ry ra rb sx sy sa sb
  have vals : Built Γ (prior k W x y a b) gs.length := by
    intro i lo hi
    unfold prior
    split
    · exact sb.num.arithmetic
    split
    · exact sa.num.arithmetic
    split
    · exact sy.num.arithmetic
    split
    · exact sx.num.arithmetic
    · omega
  refine Fits.pad (build (d:=2^238) B.base ok vals ?_) (by omega)
  intro o Δ g e τ same nums ready
  refine run (L:=g L) (l:=g l) (M:=g M) (v:=g v) (c:=g c) τ ?_ ?_ ?_ ?_ ?_ nums ready
  · rw [same _ (by simp only [len];omega)]
    simp only [prior,if_neg (show k+4 ≠ k by omega),if_neg (show k+4 ≠ k+1 by omega),
      if_neg (show k+4 ≠ k+2 by omega),if_neg (show k+4 ≠ k+3 by omega)]
    exact B.map e
  · rw [same _ (by simp only [len];omega)]
    simp only [prior,if_neg (show k+3 ≠ k by omega),if_neg (show k+3 ≠ k+1 by omega),
      if_neg (show k+3 ≠ k+2 by omega)]
    exact (rx (by decide)).map g
  · rw [same _ (by simp only [len];omega)]
    simp only [prior,if_neg (show k+2 ≠ k by omega),if_neg (show k+2 ≠ k+1 by omega)]
    exact (ry (by decide)).map g
  · rw [same _ (by simp only [len];omega)]
    simp only [prior,if_neg (show k+1 ≠ k by omega)]
    exact ra.map g
  · rw [same _ (by simp only [len];omega)]
    simp only [prior]
    exact rb.map g

/-- A pair of slots filled by a guard gives one node of the code tree. -/
theorem node {k : Nat} {ρ : Fin k → Fin n} (numbers : Built Γ ρ 0) (z : Fin k)
    (small : z.val + 1 < k) {α β : E} (p : AddSeed.Pf Γ (pairF x y (ρ z)) 0)
    (l : Tree Γ t.slots f t.reg α x d) (r : Tree Γ t.slots f t.reg β y d) :
    Tree Γ t.slots f t.reg (pair α β) (ρ z) (d+1) :=
  .node (AddSeed.pad (numbers z (Nat.zero_le _) small) (by decide))
    (AddSeed.pad p (by decide)) l r

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end

