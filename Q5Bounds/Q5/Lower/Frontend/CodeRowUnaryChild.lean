import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySmaller
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryEdge

/-! # Reach and strict order of the child in each unary branch -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_pair
  Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic (components unpair Closed)
open Prepared (telescope shiftSlots)
open Definable (pairAt reach head follows)
open Recognize (site shape child oneChild)
open Children (answer)
open MP (numMap)
open Row.Rejection (registered)
open MP.Witness (link fork into parts pairMap headAt)
open MP.Witness.Reach (Base Pull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b c i j x y z t h k v l r : Fin n}
  {ρ : Fin 17 → Fin n} {tag : Fin 17}

private theorem below (A : Base Γ) (nt : Pf Γ (number t) 512) (nv : Pf Γ (number v) 512)
    (s : Pf Γ (shape t h k v) 96) (hk : Pf Γ (successor i z) 96)
    (eq : Pf Γ (.eq k z) 0) : Pf Γ (.mem v t) (2^228) := by
  let P := number t
  let Q := number v
  let R := shape t h k v
  let S := successor i z
  let X := HF.Formula.eq k z
  have j := Force.comp (Force.addContext Γ P) (Force.addContext (P :: Γ) Q)
  have l := Force.comp (Force.addContext (Q :: P :: Γ) R)
    (Force.addContext (R :: Q :: P :: Γ) S)
  have w := Force.comp j (Force.comp l (Force.addContext (S :: R :: Q :: P :: Γ) X))
  have u := smallerEq (t:=t) (h:=h) (k:=k) (i:=i) (z:=z) (v:=v) (A.map w)
    (AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have b := u.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have c := (b.inlineProof (extra S (extra R (extra Q (extra P eq))))).inlineProof
    (extra R (extra Q (extra P hk)))
  exact pad (((c.inlineProof (extra Q (extra P s))).inlineProof (extra P nv)).inlineProof nt)
    (by decide)

private theorem rightBelow (A : Base Γ) (nt : Pf Γ (number t) 512) (nv : Pf Γ (number v) 512)
    (ny : Pf Γ (number y) 48) (p : Pf Γ (pairF x y v) 48)
    (h : Pf Γ (.mem v t) (2^228)) : Pf Γ (.mem y t) (2^229) := by
  let P := number t
  let Q := number v
  let R := number y
  let S := pairF x y v
  let X := HF.Formula.mem v t
  have j := Force.comp (Force.addContext Γ P) (Force.addContext (P :: Γ) Q)
  have l := Force.comp (Force.addContext (Q :: P :: Γ) R)
    (Force.addContext (R :: Q :: P :: Γ) S)
  have w := Force.comp j (Force.comp l (Force.addContext (S :: R :: Q :: P :: Γ) X))
  have F := (A.map w).facts
  have yv := (DecoderArithmetic.Commutative.pair (x:=x) (y:=y) (z:=v) F
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self))).2
  have yt := MP.Strict.weakStrict (z:=t) (e:=0) F
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))) yv
    (AddSeed.get List.mem_cons_self)
  have b := yt.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have c := (b.inlineProof (extra S (extra R (extra Q (extra P h))))).inlineProof
    (extra R (extra Q (extra P p)))
  exact pad (((c.inlineProof (extra Q (extra P ny))).inlineProof (extra P nv)).inlineProof nt)
    (by decide)

structure Chosen (Γ : List (HF.Formula n)) (ρ : Fin 17 → Fin n) (y : Fin n) : Prop where
  base : Base Γ
  unpairLaw : Closed Γ unpair
  guard : Pf Γ (number y) 512
  smaller : Pf Γ (.mem y (ρ 11)) (2^229)
  marked : Pf Γ (pairAt reach (ρ 7) y) (2^241)

private theorem advance (A : Base Γ) (Q : Pull)
    (nr : Pf Γ (number r) 512) (nt : Pf Γ (number t) 512) (ny : Pf Γ (number y) 512)
    (g : Pf Γ (pairAt reach r t) 96) (h : Pf Γ (.mem y t) (2^229))
    (k : Pf Γ (link t y) 1500) : Pf Γ (pairAt reach r y) (2^241) := by
  let P := pairAt reach r t
  let S := HF.Formula.mem y t
  let R := link t y
  let i := Force.comp (Force.addContext Γ P) (Force.comp (Force.addContext (P :: Γ) S)
    (Force.addContext (S :: P :: Γ) R))
  have a := MP.Witness.Reach.extendAt (r:=r) (t:=t) (y:=y)
    MP.Witness.Reach.Grow.growth MP.Witness.Reach.push Q
    ⟨A.map i,numMap i nr,numMap i nt,numMap i ny,get (.tail _ List.mem_cons_self),
      get List.mem_cons_self⟩ (get (.tail _ (.tail _ List.mem_cons_self)))
  exact pad (((a.inlineProof (extra S (extra P k))).inlineProof (extra P h)).inlineProof g)
    (by decide)

open private DecoderArithmetic.Closed.map from Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticSplit

theorem inheritRow {p : HF.Formula 17} (tag : Fin 17) (a : Pf (Rejection.tableOf registered) p d) :
    Pf (initial tag) p d := extra _ (extra _ a)

private theorem incoming (tag : Fin 17) :
    Pf (initial tag) (number 7) 512 ∧ Pf (initial tag) (number 11) 512 ∧
    Pf (initial tag) (pairAt reach 7 11) 96 := by
  have g := Rejection.atRow Ξ
  have i := Recognize.into (Row.opened Ξ) 7 Recognize.fields
  have e : Pf (initial tag) (.eq 7 16) 145 := inheritRow tag (carry i (Row.header Ξ).2)
  have nt := carry i (Row.numeric Ξ).1
  have rr := carry i (Row.details Ξ).path
  rw [Line.rename_number] at nt
  rw [Children.renamePairAt] at rr
  have E := (data tag).1.eq
  have a : Order.AtRank.Agree Strong.K (initial tag) (fun _ : Fin 1 => 16) (fun _ => 7) 150 :=
    fun _ => ⟨Order.AtRank.symm (by decide) E e,pad e (by decide)⟩
  have k := Order.AtRank.congr E (number 0) (by decide +kernel) _ _ a (by decide)
  have nr : Pf (initial tag) (number 16) 24 := inheritRow tag (Rejection.root g).1
  exact ⟨pad (ap k nr) (by decide +kernel),pad (inheritRow tag nt) (by decide),inheritRow tag rr⟩

theorem directChild (Q : Pull) {i : Fin 17} {j : Nat}
    (s : Pf (Rejection.tableOf registered) (successor i tag) 96)
    (f : Pf (Rejection.tableOf registered) (numeralF tag j) 512)
    (p : j = 29 ∨ j = 30) : Chosen (initial tag) id 4 := by
  have A := (data tag).1
  have L := Recognize.numbers Ξ
  have u : Pf (initial tag) (.eq 5 tag) 0 := get (.tail _ List.mem_cons_self)
  have a := direct A.eq (inheritRow tag L.header) (inheritRow tag L.tag)
    (inheritRow tag L.payload) (inheritRow tag L.node) (Order.AtRank.symm (by decide) A.eq u)
    (inheritRow tag f) p
  obtain ⟨r,t,g⟩ := incoming tag
  have v := pad (inheritRow tag L.payload) (show 96 ≤ 512 by decide)
  have h := pad (below A t v (inheritRow tag L.node) (inheritRow tag s) u)
    (show 2^228 ≤ 2^229 by decide)
  exact ⟨A,(data tag).2,v,h,advance A Q r t v g h a⟩

abbrev substitution := fork (initial 0) 4
abbrev subMap := shiftSlots 17 2

theorem substChild (Q : Pull) : Chosen substitution subMap 0 := by
  have k := into (initial 0) 4
  have A := (data 0).1
  have B := A.map k
  have L := Recognize.numbers Ξ
  have u : Pf (initial 0) (.eq 5 0) 0 := get (.tail _ List.mem_cons_self)
  have eq : Pf substitution (.eq 7 2) 0 := carry k u
  have w := carry k (inheritRow 0 L.node)
  have z := carry k (inheritRow 0 L.bound)
  rw [Rejection.renameShape] at w
  rw [Line.rename_num] at z
  obtain ⟨a,b,p⟩ := parts (initial 0) 4
  have ed := nested B.eq (numMap k (inheritRow 0 L.header)) (numMap k (inheritRow 0 L.tag))
    (numMap k (inheritRow 0 L.payload)) w (Order.AtRank.symm (by decide) B.eq eq)
    (pad z (by decide)) a b p
  obtain ⟨r,t,g⟩ := incoming 0
  have v := pad (inheritRow 0 L.payload) (show 96 ≤ 512 by decide)
  have h := below A t v (inheritRow 0 L.node) (inheritRow 0 L.cu) u
  have hh : Pf substitution (.mem 6 13) (2^228) := carry k h
  have h' := rightBelow B (numMap k t) (numMap k v) b p hh
  have g' := carry k g
  rw [Children.renamePairAt] at g'
  have ny := pad b (show 48 ≤ 512 by decide)
  exact ⟨B,DecoderArithmetic.Closed.map (data 0).2 k,ny,h',
    advance B Q (numMap k r) (numMap k t) ny g' h' ed⟩

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open private Recognize.putFive from Q5Bounds.Q5.Lower.Frontend.CodeRecognizeChild

/-- The outer split yields J(H,l) = y. The inner split yields J(n,b) = H.
Here b is the formula of the premise, and l is its proof payload. -/
abbrev opened (Γ : List (HF.Formula n)) (y : Fin n) := fork (fork Γ y) 1
abbrev shifted (ρ : Fin 17 → Fin n) := shiftSlots (n+2) 2 ∘ shiftSlots n 2 ∘ ρ

theorem Chosen.read (C : Chosen Γ ρ y) :
    Pf (opened Γ y) (child (shifted ρ ∘ site) (shifted ρ 7)
      (shiftSlots (n+2) 2 (shiftSlots n 2 y)) 0) (2^242) := by
  let i := into Γ y
  let j := into (fork Γ y) 1
  let k := Force.comp i j
  obtain ⟨_,nl,g⟩ := parts Γ y
  obtain ⟨nt,nb,h⟩ := parts (fork Γ y) 1
  let p := shiftSlots (n+2) 2 (shiftSlots n 2 y)
  have l : Pf (opened Γ y) (.mem p (shifted ρ 11)) (2^229) := carry k C.smaller
  have a := carry k C.marked
  rw [Children.renamePairAt] at a
  have header := headAt (C.base.map k).eq nt (numMap j nl) h (pairMap j g)
  have ny := numMap k C.guard
  have d := Recognize.childDepth (shifted ρ ∘ site) (shifted ρ 7) p 0
  exact pad (Recognize.putFive (d:=2^241) (pad l (by decide)) (pad ny (by decide))
    (pad nb (by decide)) a (pad header (by decide)) (d.trans (by decide))) (by decide)

theorem Chosen.close (C : Chosen Γ ρ y)
    (s : Pf (opened Γ y) (assignment (shifted ρ) 0) (2^244)) :
    Pf Γ (target ρ) (2^244+246) := by
  have i := DecoderArithmetic.Closed.map C.unpairLaw (into Γ y)
  have h := assemble (ρ:=shifted ρ) C.read s
  apply peel (d:=147) ρ C.unpairLaw C.guard
  exact peel (d:=48) (shiftSlots n 2 ∘ ρ) i (pad (parts Γ y).1 (by decide)) h

/-- The remaining unary assignment tests have the same form in all three
branches. The contexts contain the original screening hypothesis, tag,
and the two graphs witnessing the header of the selected proof child. -/
structure Assignments : Prop where
  generalize : Pf (opened (initial 2) 4) (assignment (shifted id) 0) (2^244)
  weaken : Pf (opened (initial 1) 4) (assignment (shifted id) 0) (2^244)
  substitute : Pf (opened substitution 0) (assignment (shifted subMap) 0) (2^244)

abbrev Test (tag : Fin 17) :=
  Children.D (.eq 5 tag :: Rejection.tableOf registered) (oneChild site 10 9 8 7) Recognize.budget

private theorem closeInitial (a : Pf (initial tag) (target id) d) (h : d ≤ 2^245) :
    Test tag := by
  have v := paySeed a
  rw [target,renameId] at v
  exact pad v ((Nat.add_le_add_left h 288).trans (by decide))

theorem Assignments.tests (a : Assignments) (Q : Pull) : Test 2 ∧ Test 1 ∧ Test 0 := by
  have L := Recognize.numbers Ξ
  have f := Recognize.nextNumeral (by decide) L.base L.ab
  have g := Recognize.nextNumeral (k:=29) (by decide) f (pad L.bc (by decide))
  have i := directChild (j:=29) Q L.ab (pad f (by decide)) (.inl rfl)
  have j := directChild (j:=30) Q L.bc (pad g (by decide)) (.inr rfl)
  have v := (substChild Q).close a.substitute
  have u := peel (d:=246) id (data 0).2 (pad (inheritRow 0 L.payload) (by decide)) v
  exact ⟨closeInitial (i.close a.generalize) (by decide),
    closeInitial (j.close a.weaken) (by decide),closeInitial u (by decide)⟩

end Q5Bounds.Frontend.SetProof.Row.Unary
end
