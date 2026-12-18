import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeGeneralize
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeGuard
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeEntry

/-! # Writing any of the three sentence cases -/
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
variable {goal : MatrixEval.P} {o : Nat} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}

open private DecoderArithmetic.Unpair.beforeStart DecoderArithmetic.Unpair.beforeStep from
  Q5Bounds.Q5.Lower.Frontend.CodeDecoderNextOrder

private theorem zeroSmall (A : Base Γ)
    (nx : AddSeed.Pf Γ (number x) 512) (nr : AddSeed.Pf Γ (number r) 0)
    (zero : AddSeed.Pf Γ (numeralF i 0) 0) (low : Pf Γ (.mem x r) d) :
    Pf Γ (.mem i r) (d+100000) := by
  rw [numeralF] at zero
  have c : DecoderArithmetic.Values.Cases Γ (DecoderArithmetic.Unpair.before 1 0) i 320 := by
    refine ⟨by decide +kernel,?_,?_⟩
    · intro m Δ f k u e
      exact DecoderArithmetic.Unpair.beforeStart (A.facts.data.map k).basis.env
        (AddSeed.pad (DecoderArithmetic.Values.carry k zero) (by decide)) e
    intro m Δ f k u v s h
    exact DecoderArithmetic.Unpair.beforeStep (a:=f i) s h
  let N := HF.Formula.mem x r
  let e := Force.addContext Γ N
  have C := MP.Witness.Reach.Grow.comparisons A
  have t : AddSeed.Pf Γ (DecoderArithmetic.Unpair.before i x) 1016 :=
    c.induct A.facts.data.seed C.empty nx
  have s := MP.Strict.weakStrict (A.map e).facts (AddSeed.extra N nx)
    (AddSeed.pad (AddSeed.extra N nr) (by decide)) (AddSeed.extra N t)
    (AddSeed.get (d:=0) List.mem_cons_self)
  exact pad ((s.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof low) (by omega)

theorem Placed.sentence (a : Placed Γ G Λ S st ρ L r R l M c v)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) z 16)
    (one : AddSeed.Pf Γ (number h) 0) (label : AddSeed.Pf Γ (numeralF h 1) 0)
    (ni : AddSeed.Pf Γ (number i) 0) (zero : AddSeed.Pf Γ (numeralF i 0) 0)
    (arg : Tree Γ st.slots ρ st.reg α x 16)
    (fresh : avoids 11 α) (p : Pf Γ (valid (S 2) (S 3) x) d) :
    Fits Γ (st.view ρ (writeAxiom α)) (max d (2^235)+2^229) := by
  let H := st.view ρ (.lt (MatrixEval.Table.plus (.var 15) α) (.var 14))
  let Q := st.view ρ (testAxiom (.var 15) α)
  change Fits Γ (H.imp Q) _
  intro size
  have hs := size
  rw [depth] at hs
  let e := Force.addContext Γ H
  let b := a.map e
  have u := b.sum (pos.map e) (arg.map e) (get List.mem_cons_self)
    (by change depth H ≤ _;omega)
  have key := b.box.plain b.book.basis u.1
  have small := zeroSmall b.book.basis (pos.map e).numeric b.box.nr (AddSeed.extra H zero) u.1
  have q := b.write (form:=true) (h:=h) (AddSeed.pad (AddSeed.extra H one) (by decide))
    (AddSeed.pad (AddSeed.extra H label) (by decide)) (pos.map e) (arg.map e)
    (litTree (AddSeed.extra H ni) (AddSeed.extra H zero) (by decide))
    (by rw [avoids];decide) fresh trivial (pad key (by omega : _ ≤ 2^235))
    (pad u.2 (by decide)) (pad small (by decide)) (extra H p)
  have y : Pf (H :: Γ) Q (max d (2^235)+2^228) := pad (q (by change depth Q ≤ _;omega)) (by omega)
  exact y.impI.enlarge (max_le le_rfl (by unfold price Strong.K;omega)) (by omega)
open DecoderArithmetic.Values (num)
open Source.Forcing.Arithmetic.Test (numeralF)

private theorem closedStep (a : Placed Γ G Λ S st ρ L r R l M c v)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) z 3)
    (arg : Tree Γ st.slots ρ st.reg (.var 16) x 3)
    (one : AddSeed.Pf Γ (number h) 0) (label : AddSeed.Pf Γ (numeralF h 1) 0)
    (ni : AddSeed.Pf Γ (number i) 0) (zero : AddSeed.Pf Γ (numeralF i 0) 0)
    (nj : AddSeed.Pf Γ (number j) 0) (tag : AddSeed.Pf Γ (numeralF j 9) 0)
    (ny : AddSeed.Pf Γ (number y) 0) (p : AddSeed.Pf Γ (pairF j x y) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (step : AddSeed.Pf Γ (successor z w) 0) :
    Fits Γ (st.view ρ closeTest) (2^237) := by
  refine (a.premise (d:=2^236) true (Input.next pos (AddSeed.pad nw (by decide))
    (step.enlarge (by decide) le_rfl)) (Input.reg arg (by decide)) (literal ni zero (by decide))
    (goal:=writeAxiom (MatrixEval.RejectPath.TheoryCode.allAt (.var 16 : E))) ?_).pad (by decide)
  intro Θ e child
  have q := generalize (d:=0) (a.book.map e)
    ((num e ny).enlarge (by decide) (by decide)) ((num e arg.numeric).enlarge (by decide) le_rfl)
    ((num e nj).enlarge (by decide) (by decide))
    (MP.Tag.mapLit e (tag.enlarge (by decide) le_rfl))
    (MP.Tag.mapPair e (p.enlarge (by decide) le_rfl)) child
  have next : Tree Γ st.slots ρ st.reg (MatrixEval.RejectPath.TheoryCode.allAt (.var 16 : E)) y 16 :=
    .node (AddSeed.pad ny (by decide)) (AddSeed.pad p (by decide))
      (litTree nj tag (by decide)) (arg.raise (by decide))
  exact ((a.map e).sentence ((pos.map e).raise (by decide)) (num e one)
    (MP.Tag.mapLit e (label.enlarge (by decide) le_rfl) |>.arithmetic)
    (num e ni) (MP.Tag.mapLit e (zero.enlarge (by decide) le_rfl) |>.arithmetic)
    (next.map e) ⟨trivial,show (16:Nat) ≠ 11 by decide⟩ q).pad (by decide)

private theorem placeClose (a : Placed Γ G Λ S st ρ L r R l M c v)
    (pos : Register st ρ 15 z) (arg : Register st ρ 16 x)
    (nz : AddSeed.Pf Γ (number z) 0) (nx : AddSeed.Pf Γ (number x) 0) :
    Fits Γ (st.view ρ closeTest) (2^241) := by
  refine (successorAt (d:=2^238+153400) a.book.basis nz ?_).pad (by decide)
  intro o₁ Θ₁ g₁ e₁ w nw step
  refine labelAt (d:=2^238+103400) (a.book.basis.map e₁) (j:=0) (by decide) ?_
  intro o₂ Θ₂ g₂ e₂ i ni zero
  let b := Force.comp e₁ e₂
  refine labelAt (d:=2^238+53400) (a.book.basis.map b) (j:=1) (by decide) ?_
  intro o₃ Θ₃ g₃ e₃ h nh one
  let t := Force.comp b e₃
  refine labelAt (d:=2^238+3400) (a.book.basis.map t) (j:=9) (by decide) ?_
  intro o₄ Θ₄ g₄ e₄ j nj nine
  let l := Force.comp t e₄
  refine pairAt (d:=2^238) (a.book.basis.map l) (AddSeed.pad nj (by decide))
    (AddSeed.pad (num l nx) (by decide)) ?_
  intro o₅ Θ₅ g₅ e₅ y ny p
  let s := Force.comp e₄ e₅
  let u := Force.comp e₃ s
  let k := Force.comp e₂ u
  let b := Force.comp e₁ k
  have lit := DecoderArithmetic.Values.carry u zero
  have lab := DecoderArithmetic.Values.carry s one
  have tag := DecoderArithmetic.Values.carry e₅ nine
  rw [Line.rename_num] at lab lit tag
  exact (closedStep (a.map b) (.reg (pos.map _) (AddSeed.pad (num b nz) (by decide)))
    (.reg (arg.map _) (AddSeed.pad (num b nx) (by decide))) (num s nh) lab (num u ni) lit
    (num e₅ nj) tag ny p (num k nw) (DecoderArithmetic.Values.succMap k step)).pad (by decide)

theorem close : Clause G Λ closeTest := by
  intro n Γ S L r R l M c v a ρ lim m Δ g i z x w nz nx _
  have b := ((a.place lim).map i).push z 15 (by decide)
  have t := (b.push x 16 (by decide)).push w 17 (by decide)
  exact placeClose t ⟨.there (.there .here),rfl,rfl⟩ ⟨.there .here,rfl,rfl⟩
    nz.num.arithmetic nx.num.arithmetic

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
