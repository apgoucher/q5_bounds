import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeExtent
import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonAllocate
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagBranch

/-! # A false sentence at a theory node requires a failed schema test

Build a table large enough for the successor of the claimed sentence
code. The scanner may choose any larger search limit. Its four existential
witnesses are selected before the invocation. The terminal row cannot
appear in this table, because that would give truth on the actual stack.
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

open MatrixEval.RejectPath
open Trail (Fits Small Stage)
open DecoderArithmetic.Values (num)
open Probe.Logic.Special.Counter (Packet withPacket)
open Comparison (Sheet Registered allocate)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {F : Fin 17 → Fin n} {L Z L₀ D₀ M₀ R c σ : Fin n}

def runner := (((Probe.Logic.stage.push 14).push 2).push 3).push 4

def slots (ρ : Fin 12 → Fin n) (r l c M : Fin n) : Fin 16 → Fin n :=
  Fin.cases M (Fin.cases c (Fin.cases l (Fin.cases r ρ)))

def tests : MatrixEval.P := .both (TheoryCode.rules 0) (.both (TheoryCode.rules 1) TheoryCode.closeRules)
def absent : MatrixEval.P := .neg (MatrixEval.Table.row 1 (.lit 0) (.var 10) (.lit 0))
def covers : MatrixEval.P := .lt (.var 10) (.var 14)

structure Active (Γ : List (HF.Formula n)) (G : HF.Formula 1) (Λ : List (HF.Formula 0))
    (S : Fin 6 → Fin n) (L r R l M c v : Fin n) : Prop where
  book : Supplied Γ G S Λ
  box : Extent Γ r R
  sheet : Sheet Γ code (four (S 2) (S 4) (S 3) (S 2)) R l M c v
  nL : AddSeed.Pf Γ (number L) 0
  sr : Small Γ L r (2^230)
  sl : Small Γ L l (2^230)
  sc : Small Γ L c (2^230)
  sm : Small Γ L M (2^230)

theorem Active.map (run : Active Γ G Λ S L r R l M c v) (e : Force.extend f Γ Δ) :
    Active Δ G Λ (f ∘ S) (f L) (f r) (f R) (f l) (f M) (f c) (f v) := by
  have tbl := run.sheet.map e
  rw [four_map] at tbl
  exact ⟨run.book.map e,run.box.map e,tbl,num e run.nL,run.sr.map e,run.sl.map e,
    run.sc.map e,run.sm.map e⟩

def Checks (G : HF.Formula 1) (Λ : List (HF.Formula 0)) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {S : Fin 6 → Fin n}
    {L r R l M c v : Fin n}, Active Γ G Λ S L r R l M c v →
    ∀ ρ : Fin 12 → Fin n, Probe.Logic.stage.Limit ρ L →
    Fits Γ (runner.view (slots ρ r l c M) tests) (2^242)

theorem send {ρ : Fin 12 → Fin n} (cls : Checks G Λ)
    (a : Active Γ G Λ S L r R l M c v) (lim : Probe.Logic.stage.Limit ρ L)
    (here : Flag.Register Probe.Logic.stage ρ 10 x)
    (nx : AddSeed.Pf Γ (number x) 0) (low : AddSeed.Pf Γ (.mem x r) 0)
    (live : Pf Γ (.mem σ (S 2)) 0)
    (deny : Pf Γ ((sat (S 2) (S 3) x σ).imp .bot) 0) :
    Fits Γ (Probe.Logic.stage.view ρ TheoryCode.missing) (2^243) := by
  let τ := slots ρ r l c M
  have rx : Flag.Register runner τ 10 x :=
    (((here.push r (by decide)).push l (by decide)).push c (by decide)).push M (by decide)
  have fail : Fits Γ (runner.view τ absent) (2^233) :=
    miss (st:=runner) (ρ:=τ) (s:=σ) (U:=S 2) (D:=S 3) (T:=S 4) (x:=x)
      (c:=c) (M:=M) (l:=l) a.book.basis a.sheet.packed a.sheet.step a.sheet.nm
      ⟨.there (.there .here),rfl,rfl⟩ ⟨.there .here,rfl,rfl⟩ ⟨.here,rfl,rfl⟩ rx nx live deny
  have tx : Probe.Calc.Tree Γ runner.slots τ runner.reg (.var 10) x 0 :=
    .reg rx (AddSeed.pad nx (by decide))
  have tr : Probe.Calc.Tree Γ runner.slots τ runner.reg (.var 14) r 0 :=
    .reg ⟨.there (.there (.there .here)),rfl,rfl⟩ (AddSeed.pad a.box.nr (by decide))
  have ok : Fits Γ (runner.view τ covers) (2^230) :=
    Probe.Calc.Tree.checkLess (t:=runner) a.book.basis tx tr (AddSeed.pad low (by decide))
      (by decide) (by decide)
  let p : MatrixEval.P := .both covers (.both tests absent)
  have b := lim.push r 14
  have y := b.push l 2
  have w := Stage.pick (j:=4) (p:=p) (y.push c 3) a.sm
    (Stage.both ok (Stage.both (cls a ρ lim) fail))
  have j := Stage.pick (j:=3) (p:=.ex 4 p) y a.sc w
  have i := Stage.pick (j:=2) (p:=.ex 3 (.ex 4 p)) b a.sl j
  exact (Stage.pick (j:=14) (p:=.ex 2 (.ex 3 (.ex 4 p))) lim a.sr i).pad (by decide)

theorem run (cls : Checks G Λ) (book : Supplied Γ G S Λ)
    (box : Extent Γ r R) (sheet : Sheet Γ code (four (S 2) (S 4) (S 3) (S 2)) R l M c v)
    (packet : Packet Γ z r l c M) (nx : AddSeed.Pf Γ (number (F 10)) 0)
    (low : AddSeed.Pf Γ (.mem (F 10) r) 0) (live : Pf Γ (.mem σ (S 2)) 0)
    (deny : Pf Γ ((sat (S 2) (S 3) (F 10) σ).imp .bot) 0) :
    Prepared.Tag.Counter Γ F z := by
  intro m Δ g e L Z l₀ D₀ M₀ h b _ H
  have s := sheet.map e
  rw [four_map] at s
  have u := book.map e
  have a : Active Δ G Λ (g ∘ S) L (g r) (g R) (g l) (g M) (g c) (g v) :=
    ⟨u,box.map e,s,b.nl,packet.radius.access e u.basis packet.index b.nl H,
      packet.length.access e u.basis packet.index b.nl H,
      packet.value.access e u.basis packet.index b.nl H,
      packet.modulus.access e u.basis packet.index b.nl H⟩
  have no := carry e deny
  rw [rename,satMap,rename] at no
  have n := num e nx
  exact send (σ:=g σ) (x:=g (F 10)) cls a (Probe.Logic.limit (g ∘ F) L Z l₀ D₀ M₀ h)
    (Probe.Logic.read10 (g ∘ F) L Z l₀ D₀ M₀ h) n (DecoderArithmetic.Values.carry e low)
    (carry e live) no

private theorem setup (cls : Checks G Λ)
    (h₁ : RawSeparate.sepF Probe.Logic.Finite.multipleTest ∈ Λ)
    (h₂ : RawSeparate.sepF Probe.Logic.Finite.productTest ∈ Λ)
    (h₃ : RawSeparate.sepF code ∈ Λ)
    (book : Supplied Γ G S Λ) (nx : AddSeed.Pf Γ (number (F 10)) 0)
    (nr : AddSeed.Pf Γ (number r) 0) (low : AddSeed.Pf Γ (.mem (F 10) r) 0)
    (live : Pf Γ (.mem σ (S 2)) 0)
    (deny : Pf Γ ((sat (S 2) (S 3) (F 10) σ).imp .bot) 0)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ z, AddSeed.Pf Δ (number z) 0 → Prepared.Tag.Counter Δ (g ∘ F) z → Pf Δ .bot d) :
    Pf Γ .bot (max (d+24000) (2^233)+80000+70000) := by
  refine withExtent (d:=max (d+24000) (2^233)+80000) book.basis nr ?_
  intro m Δ g e R box
  have t := book.map e
  have ok : Registered Δ code :=
    ⟨t.laws _ h₁,t.laws _ h₂,t.laws _ h₃,codeSize.trans (by decide)⟩
  refine allocate (d:=d+24000) t.basis t.ground ok (four (g (S 2)) (g (S 4)) (g (S 3)) (g (S 2)))
    box.nR ?_
  intro k Θ i j l M c v tbl
  rw [four_map] at tbl
  have h := Force.comp e j
  refine withPacket (q:=.bot) (d:=d) (book.basis.map h) (num h nr) tbl.nl tbl.nc tbl.nm
    (of_decide_eq_true rfl) ?_
  intro Ξ b z packet
  have a := Force.comp h b
  have no := carry a deny
  rw [rename,satMap,rename] at no
  have s := tbl.map b
  rw [four_map] at s
  have nx' := num a nx
  refine use a z packet.index ?_
  exact run (S:=(id ∘ i ∘ g) ∘ S) (σ:=i (g σ)) (F:=(id ∘ i ∘ g) ∘ F) cls
    (book.map a) (box.map (Force.comp j b)) s packet nx'
    (DecoderArithmetic.Values.carry a low) (carry a live) no

theorem finish (cls : Checks G Λ)
    (h₁ : RawSeparate.sepF Probe.Logic.Finite.multipleTest ∈ Λ)
    (h₂ : RawSeparate.sepF Probe.Logic.Finite.productTest ∈ Λ)
    (h₃ : RawSeparate.sepF code ∈ Λ) : SchemeRead G Λ := by
  intro n Γ S F σ book nx live deny use
  refine pad (Trail.nextNumber (Q:=.bot) (d:=2^243+2^240+200000) book.basis nx
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ g i r nr step
  let L := HF.Formula.mem (g (F 10)) r
  have e := Force.addContext Δ L
  have a := Force.comp i e
  have no := carry a deny
  rw [rename,satMap,rename] at no
  have nx' := num a nx
  have hit := setup (d:=2^243+2^240) (σ:=g σ) (F:=g ∘ F)
    cls h₁ h₂ h₃ (book.map a) nx' (num e nr) (AddSeed.get List.mem_cons_self)
    (carry a live) no (fun j => use (Force.comp a j))
  have eq := (book.basis.map i).facts.data.basis.env.refl (g (F 10))
  have b := DecoderArithmetic.Unpair.right (p:=.mem (g (F 10)) (g (F 10))) eq
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have l := AddSeed.ap (AddAdvance.successorTest (AddSeed.pad step (by decide)) (g (F 10))).2 b
  exact pad (hit.inlineProof (l.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
