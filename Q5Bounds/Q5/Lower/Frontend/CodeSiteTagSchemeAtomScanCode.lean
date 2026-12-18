import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableAtom

/-! # The two variable codes inside the equality and membership tests

Use a single exact parse for both the scanner address and the satisfaction
law. The terminating zero occurs only in the membership code. Both
variable codes start with the tag for a bound index.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.AtomScan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E bvar)
open MatrixEval.RejectPath.TheoryCode (eqAt memAt)
open Trail (Fits Stage)
open Probe.Calc (Tree avoids)
open Probe.Logic.Special.Counter (Exact Generate promote)
open Probe.Logic.Special.Alignment (Atomic)
open Strong (Pf pad)
open Source.Forcing.Arithmetic.Test (tagged)
variable {n m j k h : Nat} {Γ : List (HF.Formula n)}
  {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
  {a i l : Fin n}

def test (rel : Bool) (j k : Nat) : E :=
  if rel then memAt (.var j) (.var k) else eqAt (.var j) (.var k)

theorem safe (rel : Bool) (hj : j ≠ 11) (hk : k ≠ 11) : avoids 11 (test rel j k) := by
  cases rel
  · exact ⟨trivial,⟨trivial,hj⟩,trivial,hk⟩
  · exact ⟨trivial,⟨trivial,hj⟩,⟨trivial,hk⟩,trivial⟩

private theorem variableTree (x : Tree Γ st.slots ρ st.reg (.var j) i 3) :
    Generate Γ st ρ (bvar (.var j)) (h+1) 4300 :=
  Generate.node (Generate.lit (by decide)) (Generate.reg x)

theorem tree (rel : Bool) (x : Tree Γ st.slots ρ st.reg (.var j) i 3)
    (y : Tree Γ st.slots ρ st.reg (.var k) l 3) :
    Generate Γ st ρ (test rel j k) 4 (if rel then 23500 else 20700) := by
  cases rel
  · exact Generate.node (Generate.lit (by decide)) (Generate.node
      (variableTree (h:=1) (st:=st) x) (variableTree (h:=1) (st:=st) y))
  · exact Generate.node (Generate.lit (by decide)) (Generate.node
      (variableTree (h:=1) (st:=st) x)
      (Generate.node (variableTree (h:=0) (st:=st) y) (Generate.lit (by decide))))

private theorem tag (p : Exact Γ st ρ (bvar (.var j)) a (h+1))
    (x : Tree Γ st.slots ρ st.reg (.var j) i 3) :
    Pf Γ (tagged 0 a i) 36 := by
  cases p with
  | node _ eq l r =>
    rw [r.regEq x] at eq
    cases l with
    | lit _ _ lab => exact Gate.taggedAt (by decide) (promote lab) (promote eq)

theorem parse (rel : Bool) (p : Exact Γ st ρ (test rel j k) a 4)
    (x : Tree Γ st.slots ρ st.reg (.var j) i 3)
    (y : Tree Γ st.slots ρ st.reg (.var k) l 3) :
    ∃ u v, Atomic Γ (if rel then 2 else 3) a u v ∧
      Pf Γ (tagged 0 u i) 36 ∧ Pf Γ (tagged 0 v l) 36 := by
  have na := p.number
  cases rel
  · change Exact Γ st ρ (.bin .pair (.lit 3)
      (.bin .pair (bvar (.var j)) (bvar (.var k)))) a 4 at p
    cases p with
    | node _ outer lab r =>
      cases lab with
      | lit _ _ op =>
        cases r with
        | node _ inner u v =>
          exact ⟨_,_,⟨na,u.number,v.number,_,_,_,promote op,promote outer,promote inner,
            by rw [if_neg (by decide)]⟩,tag u x,tag v y⟩
  · change Exact Γ st ρ (.bin .pair (.lit 2)
      (.bin .pair (bvar (.var j)) (.bin .pair (bvar (.var k)) (.lit 0)))) a 4 at p
    cases p with
    | node _ outer lab r =>
      cases lab with
      | lit _ _ op =>
        cases r with
        | node _ inner u s =>
          cases s with
          | node _ tail v o =>
            cases o with
            | lit _ _ zero =>
              refine ⟨_,_,⟨na,u.number,v.number,_,_,_,promote op,promote outer,promote inner,?_⟩,
                tag u x,tag v y⟩
              rw [if_pos rfl]
              exact ⟨_,promote zero,promote tail⟩

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.AtomScan
end
