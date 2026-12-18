import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderRows
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqHitBindCode
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqHit
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericArithmeticHit

/-! # Adjoining a bounded quantifier using the bound table and the signed child table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Tag (mapLit mapPair)
open Row.Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a b u w x x' y z z' o i i' r t W A : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
  {every v : Bool}
attribute [local irreducible] combined Rest.rest

open private signBit explode from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateConstant

/-- Retain the active child rule as given. The other implication
follows from the opposite sign of the parent bit. -/
theorem binderSigns (book : Tag.Supplied Γ G s Λ) (every v : Bool)
    (bit : Pf Γ (numeralF o (truthTag v)) 0) (one : Pf Γ (numeralF i 1) 0)
    (kids : Pf Γ (Rest.children (every == v) W x' y u (if v then i else z)) 72) :
    Pf Γ (Rest.signs every W x' y o z i u) 130100 := by
  let E := HF.Formula.eq o i
  have s := signBit book.basis book.ground v bit one
  have sm := (Rest.signsSize every W x' y o z i u).trans (show 209 ≤ 2^245 by decide)
  cases v with
  | false =>
    have k : Pf Γ (Rest.children (!every) W x' y u z) 72 := by cases every <;> exact kids
    have bad := ap (extra E (show Pf Γ (E.imp .bot) 130000 from s))
      (get (d:=0) List.mem_cons_self)
    have no := explode (P:=Rest.children every W x' y u i) bad
    exact pad (no.imp.and (done (extra (E.imp .bot) k)).imp sm) (by decide)
  | true =>
    have k : Pf Γ (Rest.children every W x' y u i) 72 := by cases every <;> exact kids
    have bad := ap (get (p:=E.imp .bot) (d:=0) List.mem_cons_self)
      (extra (E.imp .bot) (show Pf Γ E 130000 from s))
    have no := explode (P:=Rest.children (!every) W x' y u z) bad
    exact pad ((done (extra E k)).imp.and no.imp sm) (by decide)

theorem binderResult (every : Bool) (stack₁ : Pf Γ (pairF z y r) 0)
    (stack₂ : Pf Γ (pairF z r t) 0) (bound : Pf Γ (entryF 0 W x t u) 3436)
    (signs : Pf Γ (Rest.signs every W x' y o z i u) 160000) :
    Pf Γ (Rest.bindResult every W x x' y o z i) 160108 := by
  have all : Fits Γ (Rest.bindResult every W x x' y o z i) 160108 := by
    unfold Rest.bindResult
    apply Fits.some r
    rw [Line.rename_ex]
    apply Fits.some t
    rw [Line.rename_ex,Line.rename_ex]
    apply Fits.some u
    simp only [Line.rename_and,Line.rename_pair,entryMap,Rest.signsMap]
    exact (done stack₁).and ((done stack₂).and ((done bound).and (done signs)))
  exact all ((Rest.bindSize ..).trans (by decide))

/-- Lift all the signed implications together under inclusion. -/
theorem mergeBinder (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (every : Bool) (stack₁ : Pf Γ (pairF z y r) 0) (stack₂ : Pf Γ (pairF z r t) 0)
    (term : Pf Γ (CanHit (combined Rest.rest) 0 x t u) 0)
    (fw : Pf Γ (finite W) 0) (ok : Pf Γ (accepts (combined Rest.rest) W) 0)
    (signs : Pf Γ (Rest.signs every W x' y o z i u) 130100)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ V, Pf Δ (finite V) 0 → Pf Δ (accepts (combined Rest.rest) V) 0 →
        Pf Δ (Rest.bindResult every V (f x) (f x') (f y) (f o) (f z) (f i)) 160108 →
        Pf Δ .bot d) :
    Pf Γ .bot (max (24+2^225) d + 1200) := by
  refine pad (withHit (d:=max (24+2^225) d+1000) (by decide : 0 ≤ 1) term ?_) (by omega)
  intro m Δ f j T ft vk row
  have fW := carry j fw
  have vW := carry j ok
  rw [renameFinite] at fW
  rw [renameAccepts] at vW
  refine withMerge (d:=24) (e:=d) (Q:=.bot) (book.map j) reg.union ft
    (pad fW (by decide)) vk (pad vW (by decide)) (of_decide_eq_true rfl) ?_
  intro l Ξ g h V union fin valid
  have e := Force.comp j h
  have row' := carry h row
  have signs' := carry e signs
  rw [entryMap] at row'
  rw [Rest.signsMap] at signs'
  simp only [Function.comp_apply] at signs'
  have small := Rest.signsSize every (g (f W)) (g (f x')) (g (f y)) (g (f o)) (g (f z))
    (g (f i)) (g (f u))
  have lifted := (Change.signs every).move union.right signs'
    (small.trans (by decide)) ((Rest.signsSize ..).trans (by decide))
  exact go e V fin valid (binderResult every (mapPair e stack₁) (mapPair e stack₂)
    (union.left.liftEntry (by decide : 0 ≤ 1) row') (pad lifted (by omega)))

open private Rest.Quantifier.dropSlot from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderRows

/-- The existential does not use slot 19 of the universal layout. Keeping
the outer label in that slot as well lets both cases share the subtree. -/
def BindGuards (Γ : List (HF.Formula n)) (every : Bool) (ρ : Fin 30 → Fin n) :=
  Policy.assumptions Γ ρ 25 <| Rest.guard
    ([.lit 24 0, .lit 23 1, .lit 22 2, .lit 21 3, .lit 20 (if every then 7 else 5),
      .lit 19 (if every then 9 else 10), .lit 18 10, .pair 24 23 17] ++
    Rest.orderTree 17 28 24 23 22 21 18 16 15 14 13 12 11 10 9 8 7 6 5 4 ++
    [.pair 4 27 3, .pair 20 3 2, .pair 24 2 1, .pair (if every then 19 else 18) 1 0]) .bot

private theorem someInput (ρ : Fin 30 → Fin n) (h : BindGuards Γ false ρ) :
    Policy.Input .some Γ (Rest.Quantifier.dropSlot ρ) := by
  change Policy.assumptions Γ (Rest.Quantifier.dropSlot ρ) 24 Rest.someBody
  simp only [BindGuards,Rest.someBody,Rest.orderTree,List.cons_append,List.nil_append,
    Rest.guard,List.foldr,Rest.Guard.test,Policy.assumptions,Line.rename_num,Line.rename_pair] at h ⊢
  obtain ⟨zero,one,two,three',op,_,rest⟩ := h
  exact ⟨zero,one,two,three',op,rest⟩

private theorem allInput (ρ : Fin 30 → Fin n) (h : BindGuards Γ true ρ) :
    Policy.Input .all Γ ρ := by
  change Policy.assumptions Γ ρ 25 Rest.allBody
  simp only [BindGuards,Rest.allBody,Rest.orderTree,List.cons_append,List.nil_append,
    Rest.guard,List.foldr,Rest.Guard.test,Policy.assumptions,Line.rename_num,Line.rename_pair] at h ⊢
  exact h

theorem BindGuards.hit (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (ρ : Fin 30 → Fin n) (h : BindGuards Γ every ρ)
    (na : Pf Γ (number (ρ 0)) 0) (ny : Pf Γ (number (ρ 26)) 0) (no : Pf Γ (number (ρ 25)) 0)
    (fw : Pf Γ (finite (ρ 29)) 0) (ok : Pf Γ (accepts (combined Rest.rest) (ρ 29)) 0)
    (result : Pf Γ (Rest.bindResult every (ρ 29) (ρ 28) (ρ 27) (ρ 26) (ρ 25) (ρ 24) (ρ 23)) 160109) :
    Pf Γ (CanHit (combined Rest.rest) 1 (ρ 0) (ρ 26) (ρ 25)) (160109+2^237) := by
  cases every
  · have out : Pf Γ (rename (Rest.Quantifier.dropSlot ρ) Policy.some.result) 160109 := by
      change Pf Γ (rename (Rest.Quantifier.dropSlot ρ) (Rest.bindResult false 28 27 26 25 24 23 22)) _
      rw [Rest.bindMap]
      exact result
    exact (someInput ρ h).hit book reg.union add (W:=ρ 29) rfl na.arithmetic
      ny.arithmetic no.arithmetic fw ok out
  · have input := allInput ρ h
    have out : Pf Γ (rename ρ Policy.all.result) 160109 := by
      change Pf Γ (rename ρ (Rest.bindResult true 29 28 27 26 25 24 23)) _
      rw [Rest.bindMap]
      exact result
    exact input.hit book reg.union add (W:=ρ 29) rfl na.arithmetic
      ny.arithmetic no.arithmetic fw ok out

/-- Choose the representatives used inside the order test. The variable
code and the conclusion each depend on both zero and one. -/
private theorem alignLabels (book : Tag.Supplied Γ G s Λ)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF i 1) 0)
    (zero' : Pf Γ (numeralF z' 0) 0) (one' : Pf Γ (numeralF i' 1) 0)
    (out : Pf Γ (Rest.bindResult every W x x' y o z i) 160108) :
    Pf Γ (Rest.bindResult every W x x' y o z' i') 160109 := by
  let ρ (j k : Fin n) : Fin 7 → Fin n :=
    Fin.cases W (Fin.cases x (Fin.cases x' (Fin.cases y (three o j k))))
  have ez := Policy.sameLit book.basis (by decide : 0 ≤ 31) zero zero'
  have ei := Policy.sameLit book.basis (by decide : 1 ≤ 31) one one'
  have same (a : Fin n) : Pf Γ (.eq a a) 70005 ∧ Pf Γ (.eq a a) 70005 := by
    have r := Order.AtRank.refl (k:=K) (by decide) book.basis.eq a
    exact ⟨pad r (by decide),pad r (by decide)⟩
  have rel : Order.AtRank.Agree K Γ (ρ z i) (ρ z' i') 70005 := by
    refine Fin.cases (same W) (Fin.cases (same x) (Fin.cases (same x')
      (Fin.cases (same y) (Fin.cases (same o) (Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0))))))
    · exact ⟨pad ez (by decide),Order.AtRank.symm (by decide) book.basis.eq ez⟩
    · exact ⟨pad ei (by decide),Order.AtRank.symm (by decide) book.basis.eq ei⟩
  have sz := Rest.bindSize every (0 : Fin 7) 1 2 3 4 5 6
  have step := Order.AtRank.congr book.basis.eq (Rest.bindResult every 0 1 2 3 4 5 6)
    (by unfold K; omega) _ _ rel (by decide)
  rw [Rest.bindMap,Rest.bindMap] at step
  exact pad (ap step out) (by omega)

private theorem alignVariable (book : Tag.Supplied Γ G s Λ)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF i 1) 0)
    (zero' : Pf Γ (numeralF z' 0) 0) (one' : Pf Γ (numeralF i' 1) 0)
    (var : Pf Γ (pairF z i r) 0) : Pf Γ (pairF z' i' r) (2^229) := by
  have ez := Policy.sameLit book.basis (by decide : 0 ≤ 31) zero zero'
  have ei := Policy.sameLit book.basis (by decide : 1 ≤ 31) one one'
  have rel : Order.AtRank.Agree K Γ (three z i r) (three z' i' r) 70005 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0))
    · exact ⟨pad ez (by decide),Order.AtRank.symm (by decide) book.basis.eq ez⟩
    · exact ⟨pad ei (by decide),Order.AtRank.symm (by decide) book.basis.eq ei⟩
    · have h := Order.AtRank.refl (k:=K) (by decide) book.basis.eq r
      exact ⟨pad h (by decide),pad h (by decide)⟩
  have step := Order.AtRank.congr book.basis.eq (pairF 0 1 2)
    (by rw [Row.MP.Tag.size]; decide) _ _ rel (by decide)
  rw [Line.rename_pair,Line.rename_pair,Row.MP.Tag.size] at step
  exact pad (ap step var) (by decide)

private theorem bindOnTable (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ) (add : adjoinF ∈ Λ)
    (code : BindCode Γ every x x' a)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF i 1) 0)
    (fw : Pf Γ (finite W) 0) (ok : Pf Γ (accepts (combined Rest.rest) W) 0)
    (out : Pf Γ (Rest.bindResult every W x x' y o z i) 160108) :
    Pf Γ (CanHit (combined Rest.rest) 1 a y o) (2^237+2^232) := by
  obtain ⟨tag,z₀,op,z₁,i₁,r,l,p,q,b,htag,hz₀,hop,hz₁,hi₁,vr,less,args,body,sort,root⟩ := code
  obtain ⟨z',i',two,three',ten,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,
    zero',one',t2,t3,t10,h16,h15,h14,h13,h12,h11,h10,h9,h8,h7,h6,h5,h4⟩ := less
  let ρ : Fin 30 → Fin n := fun j => match j.val with
    | 0 => a | 1 => b | 2 => q | 3 => p | 4 => l | 5 => p5 | 6 => p6
    | 7 => p7 | 8 => p8 | 9 => p9 | 10 => p10 | 11 => p11 | 12 => p12
    | 13 => p13 | 14 => p14 | 15 => p15 | 16 => p16 | 17 => r
    | 18 => ten | 19 => tag | 20 => op | 21 => three' | 22 => two
    | 23 => i' | 24 => z' | 25 => o | 26 => y | 27 => x' | 28 => x | _ => W
  let P := pairF (ρ (if every then 19 else 18)) b a
  let Q := pairF z' q b
  let R := pairF z' i' r
  have first : Pf Γ P (2^229) := by
    cases every
    · exact changePairTag book.basis (by decide : 10 ≤ 31) htag t10 root
    · exact pad root (by decide)
  have second := changePairTag book.basis (by decide : 0 ≤ 31) hz₀ zero' sort
  have third := alignVariable book hz₁ hi₁ zero' one' vr
  have result := alignLabels book zero one zero' one' out
  let Δ := P::Q::R::Γ
  have j := Force.comp (Force.addContext Γ R)
    (Force.comp (Force.addContext _ Q) (Force.addContext _ P))
  have wk {H : HF.Formula n} {d : Nat} (h : Pf Γ H d) : Pf Δ H d :=
    extra P (extra Q (extra R h))
  have input : BindGuards Δ every ρ := by
    have mid : Pf Γ (numeralF op (if every then (7 : Fin 11) else 5).val) 0 := by
      cases every <;> exact hop
    have top : Pf Γ (numeralF tag (if every then (9 : Fin 11) else 10).val) 0 := by
      cases every <;> exact htag
    simp only [BindGuards,Rest.orderTree,List.cons_append,List.nil_append,
      Rest.guard,List.foldr,Rest.Guard.test,Policy.assumptions,Line.rename_num,Line.rename_pair]
    exact ⟨wk zero',wk one',wk t2,wk t3,wk mid,wk top,wk t10,
      get (p:=R) (.tail _ (.tail _ List.mem_cons_self)),
      wk h16,wk h15,wk h14,wk h13,wk h12,wk h11,wk h10,wk h9,wk h8,wk h7,wk h6,wk h5,wk h4,
      wk args,wk body,get (p:=Q) (.tail _ List.mem_cons_self),get (p:=P) List.mem_cons_self,trivial⟩
  have hit := BindGuards.hit (book.map j) reg add ρ input (wk na) (wk ny) (wk no)
    (wk fw) (wk ok) (wk result)
  exact pad (((hit.inlineProof (extra Q (extra R first))).inlineProof (extra R second)).inlineProof
    third) (by decide)

/-- For existential truth and universal falsity, the supplied children
rule gives a single witness. In the other cases it covers every index
below the same bound u. Both shapes use one accepted finite table. -/
theorem binderHit (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ) (add : adjoinF ∈ Λ)
    (every v : Bool) (code : BindCode Γ every x x' a)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (bit : Pf Γ (numeralF o (truthTag v)) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF i 1) 0)
    (stack₁ : Pf Γ (pairF z y r) 0) (stack₂ : Pf Γ (pairF z r t) 0)
    (term : Pf Γ (CanHit (combined Rest.rest) 0 x t u) 0)
    (fw : Pf Γ (finite W) 0) (ok : Pf Γ (accepts (combined Rest.rest) W) 0)
    (kids : Pf Γ (Rest.children (every == v) W x' y u (if v then i else z)) 72) :
    Pf Γ (CanHit (combined Rest.rest) 1 a y o) (2^237+2^236) := by
  let L := (CanHit (combined Rest.rest) 1 a y o).imp .bot
  have j := Force.addContext Γ L
  have signs := binderSigns (z:=z) book every v bit one kids
  have bad : Pf (L::Γ) .bot (2^237+2^232+1300) := by
    refine pad (mergeBinder (d:=2^237+2^232+1) (book.map j) reg every
      (extra L stack₁) (extra L stack₂) (extra L term)
      (extra L fw) (extra L ok) (extra L signs) ?_) (by decide)
    intro m Δ f h V fin valid out
    have e := Force.comp j h
    have hit := bindOnTable (book.map e) reg add (code.map e)
      (Row.MP.numMap e na) (Row.MP.numMap e ny) (Row.MP.numMap e no)
      (mapLit e zero) (mapLit e one) fin valid out
    have deny := carry h (get (Γ:=L::Γ) (p:=L) (d:=0) List.mem_cons_self)
    unfold L at deny
    rw [rename,canHitMap] at deny
    exact ap deny hit
  have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=1) (by decide) a y o
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [price,K,L,depth]; omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
