import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstBook
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstVariable

/-! # Substitution of a free variable at an arbitrary binder depth

Register 16 gives the index and register 19 a candidate term. Reading
field 2 gives evidence that the vector maps the former to the latter.
The assignment comparison then supplies the term equation at this
very depth, with no syntactic induction on the term.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open Strong (Pf pad get extra ap carry)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open MatrixEval (P E)
open MatrixEval.Table (row)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Logic.Special.Counter (Coordinate Output Issue contextAt remainingPrice chooseLabel)
open Row.Unary.Subst.Finite (field fieldMap fieldBound Compressed)
open Recognize (site)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m u d j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n}
  {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
  {N V L R z a b v l M h : Fin n} {α β γ : E} {p : P}

open Row.Rejection.Flag (Register)
open Trail.Stage.Clause (free)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF)
open Row.Unary.Subst (replacement getMap)
variable {i y : Fin n}

private theorem Book.replaceHit (q : Book Γ t f ρ N V L R)
    (pos : Tree Γ t.slots f t.reg (.var 15) z 3)
    (arg : Tree Γ t.slots f t.reg (.var 16) i 2)
    (val : Tree Γ t.slots f t.reg (.var 19) y 3)
    (lt : Pf Γ (.mem i N) (2^231)) (picked : Pf Γ (getF V i y) 0) :
    Fits Γ (t.view f (Stage.Clause.hit 0 (free (.var 16)) (.var 19))) (2^232) := by
  intro size
  refine pad (atVariable (t:=t) (j:=1) (d:=2^231+2^224+2^220+15000)
    q.base (by decide) arg size ?_) (by decide)
  intro u Δ g e x nx tag vx
  have p := q.map e
  have h := carry e picked
  rw [getMap] at h
  have ok := replacement (z:=g z) p.scope
    ((arg.map e).numeric.enlarge (by decide) le_rfl) (carry e lt)
    (nx.enlarge (by decide) (by decide)) tag ((val.map e).numeric.enlarge (by decide) le_rfl) h
  have w := p.hit (j:=0) (by decide) (pos.map e) vx (val.map e)
    ⟨trivial,show (16:Nat) ≠ 11 by decide⟩ (show (19:Nat) ≠ 11 by decide) ok
  rw [Stage.view,Line.rename_comp]
  exact pad (w (by rw [Stage.view,depth_rename] at size ⊢;exact size)) (by decide)

theorem Book.replace (q : Book Γ t f ρ N V L R)
    (pos : Tree Γ t.slots f t.reg (.var 15) z 3)
    (count : Tree Γ t.slots f t.reg (.var 10) N 3)
    (vec : Register t f 12 V) (arg : Register t f 16 i) (val : Register t f 19 y)
    (nv : AddSeed.Pf Γ (number V) 512) (ni : AddSeed.Pf Γ (number i) 512)
    (ny : AddSeed.Pf Γ (number y) 512) :
    Fits Γ (t.view f Stage.Clause.replace) remainingPrice := by
  let H := t.view f (.lt (.var 16) (.var 10))
  let e := Force.addContext Γ H
  let rest := P.imp (row 2 (.var 12) (.var 16) (.var 19))
    (Stage.Clause.hit 0 (free (.var 16)) (.var 19))
  refine Fits.pad (skipPremise (t:=t) (f:=f) (.eq (.var 7) (.lit 31))
    (q:=.imp (.lt (.var 16) (.var 10)) rest) (d:=2^232+30100) ?_) (by decide)
  change Fits Γ (H.imp (t.view f rest)) _
  intro size
  have hs := size
  rw [depth] at hs
  have tree : Tree Γ t.slots f t.reg (.var 16) i 3 := .reg arg ni
  have low := Tree.readLess (t:=t) (f:=f) (q.base.map e) (tree.map e) (count.map e)
    (get List.mem_cons_self) (by change depth H ≤ _; omega)
  have use : Fits (H::Γ) (t.view f rest) (max (2^232) (2^232+30000)+6) := by
    refine (q.map e).premise (j:=2) (d:=2^232) (by decide)
      (Coordinate.reg vec (by decide)) (Coordinate.reg arg (by decide))
      (Coordinate.reg val (by decide)) (AddSeed.extra H nv)
      (AddSeed.extra H ni) (AddSeed.extra H ny) ?_
    intro Θ j slot
    have k := Force.comp e j
    exact (q.map k).replaceHit (pos.map k) (.reg arg (DecoderArithmetic.Values.num k ni))
      (.reg val (DecoderArithmetic.Values.num k ny)) (carry j low) slot
  exact pad (use.imp size) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
