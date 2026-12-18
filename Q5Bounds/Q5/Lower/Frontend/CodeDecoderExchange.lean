import Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchangeStep

/-! # Addition at a successor in the first position

The iteration is already unique on its numerical domain. Align
the first witness with the given sum, then identify the second
witness by extensionality of successor sets. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open private Unpair.twoOpen Unpair.underTwo from Q5Bounds.Q5.Lower.Frontend.CodeDecoderNext
open GroundMatrix.Terms

variable {c : Fin n}

theorem moveOutput (E : Env Γ) (l : Pf Γ (.eq x y) 24000) (g : Pf Γ (plus i j x) 48) :
    Pf Γ (plus i j y) 26000 := by
  have h : AddAdvance.Agree Γ (three i j x) (three i j y) 25000 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun a => a.elim0))
    · exact ⟨pad (E.refl i) (by decide),pad (E.refl i) (by decide)⟩
    · exact ⟨pad (E.refl j) (by decide),pad (E.refl j) (by decide)⟩
    exact ⟨pad l (by decide),pad (E.symm l) (by decide)⟩
  have a := congrFull E (plus 0 1 2) (by rw [Unpair.plusDepth]; decide) _ _ h (by decide)
  rw [Line.rename_plus,Line.rename_plus,Unpair.plusDepth] at a
  exact pad (ap a g) (by decide)

theorem nextEq (E : Env Γ) (l : Pf Γ (.eq t y) 22002)
    (a : Pf Γ (successor t u) 48) (b : Pf Γ (successor y c) 24) :
    Pf Γ (.eq u c) 24000 := by
  let p := HF.Formula.eq t y
  let q := successor t u
  let r := successor y u
  have g := shiftSucc (x:=t) (y:=y) (a:=u) ((E.push p).push q)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have h := (g.inlineProof (extra p a)).inlineProof l
  have e := sameSucc (x:=y) (a:=u) (b:=c) (E.push r)
    (get List.mem_cons_self) (extra r b)
  exact pad (e.inlineProof h) (by decide)

theorem leftAddSmall (A : Data Γ) (C : Compare Γ) (I : AddInd Γ)
    (sx : Pf Γ (successor x b) 24) (sy : Pf Γ (successor y c) 24)
    (p : Pf Γ (plus x i y) 48) : Pf Γ (plus b i c) 26096 := by
  have z : Pf Γ (AddAdvance.graph x i y) 48 := p
  have r : price (AddAdvance.graph x i y) ≤ K := by rw [price,AddAdvance.graphDepth]; decide
  have l := z.left r
  have ni := (z.right r).left
    (by simp only [price,depth_and,AddAdvance.numDepth,AddAdvance.runDepth]; decide)
  have a := addSpecialize (adjacent A I (pad l (by decide)) (pad ni (by decide))) sx
  refine takeAddPair (p:=plus b i c) (e:=26000) a (by rw [Unpair.plusDepth]; decide) ?_
  intro k Δ f j t u l s g
  rw [Line.rename_plus]
  have E := (A.map j).basis.env
  have eq := sameAdd (A.map j) (closedMap j C) (pad l (by decide)) (plusMap j p)
  exact moveOutput E (nextEq E eq s (succMap j sy)) g

theorem leftAdd (A : Data Γ) (C : Compare Γ) (I : AddInd Γ)
    (sx : Pf Γ (successor x b) 24) (sy : Pf Γ (successor y c) 24)
    (p : Pf Γ (plus x i y) 48) : Pf Γ (plus b i c) (2^190) :=
  pad (leftAddSmall A C I sx sy p) (by decide)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
end
