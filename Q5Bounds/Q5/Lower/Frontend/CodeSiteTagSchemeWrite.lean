import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeRules
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableEmit

/-! # Reading and writing the schema table at its actual scanner registers -/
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

structure Placed (Γ : List (HF.Formula n)) (G : HF.Formula 1) (Λ : List (HF.Formula 0))
    (S : Fin 6 → Fin n) (st : Stage C m) (ρ : Fin m → Fin n) (L r R l M c v : Fin n) : Prop
    extends Active Γ G Λ S L r R l M c v where
  lim : st.Limit ρ L
  top : Register st ρ 14 r
  len : Register st ρ 2 l
  val : Register st ρ 3 c
  factor : Register st ρ 4 M

theorem Active.place (a : Active Γ G Λ S L r R l M c v) {σ : Fin 12 → Fin n}
    (lim : Probe.Logic.stage.Limit σ L) :
    Placed Γ G Λ S runner (slots σ r l c M) L r R l M c v :=
  ⟨a,(((lim.push r 14).push l 2).push c 3).push M 4,
    ⟨.there (.there (.there .here)),rfl,rfl⟩,⟨.there (.there .here),rfl,rfl⟩,
    ⟨.there .here,rfl,rfl⟩,⟨.here,rfl,rfl⟩⟩

theorem Placed.map {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}
    (a : Placed Γ G Λ S st ρ L r R l M c v) (e : Force.extend g Γ Θ) :
    Placed Θ G Λ (g ∘ S) st (g ∘ ρ) (g L) (g r) (g R) (g l) (g M) (g c) (g v) :=
  ⟨a.toActive.map e,a.lim.map g,a.top.map g,a.len.map g,a.val.map g,a.factor.map g⟩

theorem Placed.push (a : Placed Γ G Λ S st ρ L r R l M c v)
    (x : Fin n) (j : Nat) (hj : 15 ≤ j) :
    Placed Γ G Λ S (st.push j) (Fin.cases x ρ) L r R l M c v :=
  ⟨a.toActive,a.lim.push x j,a.top.push x (by omega),a.len.push x (by omega),
    a.val.push x (by omega),a.factor.push x (by omega)⟩

theorem Placed.read (a : Placed Γ G Λ S st ρ L r R l M c v)
    (inZ : Input Γ st ρ α z) (inX : Input Γ st ρ β x) (inY : Input Γ st ρ γ y)
    (sm : depth (st.view ρ (MatrixEval.Table.row (if form then 1 else 0) α β γ)) ≤ 2^245) :
    Pf (st.view ρ (MatrixEval.Table.row (if form then 1 else 0) α β γ) :: Γ)
       (row form (S 2) (S 4) (S 3) z x y) (2^232+25000) :=
  fromRow (form:=form) a.book.basis a.sheet.packed a.sheet.step a.sheet.nm
    a.len a.val a.factor inZ inX inY sm

theorem Active.issue (a : Active Γ G Λ S L r R l M c v)
    (p : Pf Γ (row form (S 2) (S 4) (S 3) z x y) d) :
    Issue Γ (if form then 1 else 0) z x y h l M v (max d (2^225)+3500) := by
  intro m Δ g i id r w s u B addr md low
  have t := carry i p
  rw [rowMap] at t
  let A := a.map i
  exact Table.write A.sheet.packed addr (Gate.baseContext A.book.basis A.book.ground) md low t

theorem Placed.output (a : Placed Γ G Λ S st ρ L r R l M c v) :
    Output Γ st ρ L R l M c v :=
  ⟨a.book.basis,a.lim,a.len,a.val,a.factor,AddSeed.pad a.sheet.nl (by decide),
    AddSeed.pad a.sheet.nm (by decide),AddSeed.pad a.sheet.nc (by decide),
    AddSeed.pad a.nL (by decide),a.sc,a.sheet.step,a.sheet.capacity⟩

theorem Placed.write (a : Placed Γ G Λ S st ρ L r R l M c v)
    (nh : AddSeed.Pf Γ (number h) 512)
    (tag : AddSeed.Pf Γ (numeralF h (if form then 1 else 0)) 24)
    (az : Tree Γ st.slots ρ st.reg α z 16)
    (aa : Tree Γ st.slots ρ st.reg β x 16) (ab : Tree Γ st.slots ρ st.reg γ y 16)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (lz : Pf Γ (.mem z R) e) (la : Pf Γ (.mem x r) e) (lb : Pf Γ (.mem y r) e)
    (p : Pf Γ (row form (S 2) (S 4) (S 3) z x y) d) :
    Fits Γ (st.view ρ (MatrixEval.Table.row (if form then 1 else 0) α β γ))
      (max (max d e) (2^231)+2^228) := by
  have f := a.box.plain a.book.basis la
  have g := a.box.plain a.book.basis lb
  exact (a.output.writeWide (by split <;> decide) nh tag az aa ab fz fa fb
    (pad lz (by omega)) f g (a.toActive.issue p)).pad (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
